package com.sergio.grovebound;

import android.app.Activity;
import android.os.Bundle;
import android.webkit.JavascriptInterface;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.net.wifi.WifiManager;
import org.json.JSONArray;
import org.json.JSONObject;
import java.io.*;
import java.net.*;
import java.nio.charset.StandardCharsets;
import java.util.*;
import java.util.concurrent.*;

public class MainActivity extends Activity {
  private static final int TCP_PORT=47777, UDP_PORT=47778;
  private WebView web;
  private WifiManager.MulticastLock multicastLock;
  private final ExecutorService net=Executors.newCachedThreadPool();
  private final Set<Client> clients=Collections.newSetFromMap(new ConcurrentHashMap<Client,Boolean>());
  private volatile ServerSocket server;
  private volatile boolean hosting=false, roomPrivate=false, gameStarted=false;
  private volatile int maxPlayers=2;
  private int playerCount(){return clients.size()+1;}
  private volatile String roomPassword="", roomName="Mundo Grovebound", hostName="Anfitrión";
  private volatile DatagramSocket discoverySocket;
  private final Object sendLock=new Object();

  @Override public void onCreate(Bundle state){
    super.onCreate(state);
    getWindow().getDecorView().setSystemUiVisibility(5894|1024|512|4096);
    web=new WebView(this); web.setBackgroundColor(0xFF0B120E);
    WebSettings settings=web.getSettings(); settings.setJavaScriptEnabled(true); settings.setDomStorageEnabled(true); settings.setMediaPlaybackRequiresUserGesture(false);
    web.setWebViewClient(new WebViewClient()); web.addJavascriptInterface(new LanBridge(),"GroveboundLan");
    setContentView(web);
    WifiManager wifi=(WifiManager)getApplicationContext().getSystemService(WIFI_SERVICE);
    if(wifi!=null){multicastLock=wifi.createMulticastLock("grovebound-lan-discovery");multicastLock.setReferenceCounted(false);multicastLock.acquire();}
    web.loadUrl("file:///android_asset/index.html");
  }
  private void dispatch(String msg){ runOnUiThread(()->{if(web!=null)web.evaluateJavascript("window.GroveLan && window.GroveLan.receive("+JSONObject.quote(msg)+")",null);}); }
  private String localAddress(){
    try{Enumeration<NetworkInterface> ns=NetworkInterface.getNetworkInterfaces();while(ns.hasMoreElements()){NetworkInterface n=ns.nextElement();if(!n.isUp()||n.isLoopback())continue;Enumeration<InetAddress> as=n.getInetAddresses();while(as.hasMoreElements()){InetAddress a=as.nextElement();if(a instanceof Inet4Address&&!a.isLoopbackAddress()){String name=n.getName().toLowerCase(Locale.ROOT);if(name.contains("wlan")||name.contains("wifi"))return a.getHostAddress();}}}}catch(Exception ignored){} return "";
  }
  private JSONObject lobby(){
    JSONObject o=new JSONObject();try{o.put("type","lobby");o.put("host",true);o.put("players",playerCount());o.put("maxPlayers",maxPlayers);o.put("private",roomPrivate);o.put("started",gameStarted);o.put("name",roomName);JSONArray names=new JSONArray();names.put(hostName);for(Client c:clients)if(c.alive)names.put(c.name);o.put("playerNames",names);}catch(Exception ignored){}return o;
  }
  private void broadcast(String line){for(Client c:clients)c.write(line);dispatch(line);}
  private void relayFrom(Client source,String line){for(Client target:clients)if(target!=source)target.write(line);dispatch(line);}
  private void broadcastLobby(){broadcast(lobby().toString());}
  private void closeRoom(){
    hosting=false;gameStarted=false;
    try{if(server!=null)server.close();}catch(Exception ignored){} server=null;
    for(Client c:new ArrayList<>(clients))c.close();clients.clear();
    try{if(discoverySocket!=null)discoverySocket.close();}catch(Exception ignored){} discoverySocket=null;
  }
  private class Client{
    final Socket socket; final BufferedWriter out; volatile boolean alive=true; String name="Jugador";
    Client(Socket s)throws Exception{socket=s;out=new BufferedWriter(new OutputStreamWriter(s.getOutputStream(),StandardCharsets.UTF_8));}
    void write(String line){if(!alive)return;try{synchronized(out){out.write(line);out.newLine();out.flush();}}catch(Exception e){close();}}
    void close(){alive=false;clients.remove(this);try{socket.close();}catch(Exception ignored){}if(hosting)broadcastLobby();}
  }
  private void handleClient(Socket socket){
    Client c=null;
    try{
      socket.setSoTimeout(10000); c=new Client(socket);
      BufferedReader in=new BufferedReader(new InputStreamReader(socket.getInputStream(),StandardCharsets.UTF_8));
      String first=in.readLine();if(first==null||first.length()>4096){socket.close();return;}
      JSONObject hello=new JSONObject(first);
      if(!"join".equals(hello.optString("type"))){socket.close();return;}
      String supplied=hello.optString("password","");
      if(roomPrivate&&!roomPassword.equals(supplied)){c.write("{\"type\":\"rejected\",\"reason\":\"Contraseña incorrecta\"}");c.close();return;}
      if(!hosting||playerCount()>=maxPlayers||gameStarted){c.write("{\"type\":\"rejected\",\"reason\":\"La sala está llena o cerrada\"}");c.close();return;}
      String requestedName=hello.optString("name","Jugador").replaceAll("[\\r\\n]","").trim();if(requestedName.isEmpty())requestedName="Jugador";c.name=requestedName.length()>18?requestedName.substring(0,18):requestedName;socket.setSoTimeout(0);clients.add(c);
      c.write("{\"type\":\"joined\",\"players\":"+ (clients.size()+1)+",\"maxPlayers\":"+maxPlayers+"}");
      broadcastLobby();
      String line;while(c.alive&&(line=in.readLine())!=null){if(line.length()>250000)continue;JSONObject msg=new JSONObject(line);String type=msg.optString("type","");
        if("player".equals(type)||"hello".equals(type)||"world".equals(type)){relayFrom(c,line);}else if("sharedChest".equals(type)){dispatch(line);}
      }
    }catch(Exception ignored){}finally{if(c!=null)c.close();else try{socket.close();}catch(Exception ignored){}}
  }
  private class LanBridge{
    @JavascriptInterface public String createRoom(int players,String password,String name){
      try{
        closeRoom();maxPlayers=Math.max(2,Math.min(8,players));roomPrivate=password!=null&&!password.isEmpty();
        if(roomPrivate&&!password.matches("\\d{2,4}"))return "ERROR: La contraseña debe tener 2 a 4 dígitos.";
        roomPassword=roomPrivate?password:"";String cleanName=name==null?"Anfitrión":name.replaceAll("[\\r\\n]","").trim();if(cleanName.isEmpty())cleanName="Anfitrión";hostName=cleanName.length()>18?cleanName.substring(0,18):cleanName;gameStarted=false;server=new ServerSocket();server.setReuseAddress(true);server.bind(new InetSocketAddress(TCP_PORT),16);hosting=true;
        if(localAddress().isEmpty()){closeRoom();return "ERROR: Activa el Wi-Fi y vuelve a intentarlo.";}
        ServerSocket listening=server;net.execute(()->{while(hosting&&!listening.isClosed()){try{Socket s=listening.accept();net.execute(()->handleClient(s));}catch(Exception e){if(hosting)dispatch("{\"type\":\"error\",\"message\":\"Error aceptando jugador\"}");}}});
        net.execute(()->{
          try{DatagramSocket ds=new DatagramSocket(UDP_PORT);ds.setBroadcast(true);discoverySocket=ds;byte[] buf=new byte[1024];
            while(hosting&&!ds.isClosed()){DatagramPacket p=new DatagramPacket(buf,buf.length);ds.receive(p);String q=new String(p.getData(),p.getOffset(),p.getLength(),StandardCharsets.UTF_8);
              if("GROVEBOUND_DISCOVER".equals(q)){JSONObject reply=new JSONObject();reply.put("type","GROVEBOUND_ROOM");reply.put("name",roomName);reply.put("ip",localAddress());reply.put("port",TCP_PORT);reply.put("players",playerCount());reply.put("maxPlayers",maxPlayers);reply.put("private",roomPrivate);byte[] data=reply.toString().getBytes(StandardCharsets.UTF_8);ds.send(new DatagramPacket(data,data.length,p.getAddress(),p.getPort()));}}
          }catch(Exception ignored){}
        });
        return localAddress()+":"+TCP_PORT;
      }catch(Exception e){closeRoom();return "ERROR: "+e.getMessage();}
    }
    @JavascriptInterface public String discoverRooms(){
      JSONArray found=new JSONArray();try(DatagramSocket ds=new DatagramSocket()){
        ds.setBroadcast(true);ds.setSoTimeout(1200);byte[] ask="GROVEBOUND_DISCOVER".getBytes(StandardCharsets.UTF_8);
        ds.send(new DatagramPacket(ask,ask.length,InetAddress.getByName("255.255.255.255"),UDP_PORT));
        long until=System.currentTimeMillis()+1200;while(System.currentTimeMillis()<until){try{byte[] b=new byte[2048];DatagramPacket p=new DatagramPacket(b,b.length);ds.receive(p);JSONObject o=new JSONObject(new String(p.getData(),p.getOffset(),p.getLength(),StandardCharsets.UTF_8));if("GROVEBOUND_ROOM".equals(o.optString("type")))found.put(o);}catch(SocketTimeoutException e){break;}}
      }catch(Exception ignored){}return found.toString();
    }
    @JavascriptInterface public String joinRoom(String ip,String password,String name){
      try{Socket s=new Socket();s.connect(new InetSocketAddress(ip.trim(),TCP_PORT),5000);BufferedWriter w=new BufferedWriter(new OutputStreamWriter(s.getOutputStream(),StandardCharsets.UTF_8));JSONObject h=new JSONObject();h.put("type","join");h.put("password",password==null?"":password);h.put("name",name==null?"Jugador":name);w.write(h.toString());w.newLine();w.flush();
        ClientConnection c=new ClientConnection(s,w);activeClient=c;net.execute(()->c.read());return "OK";
      }catch(Exception e){return "ERROR: "+e.getMessage();}
    }
    @JavascriptInterface public boolean send(String message){
      try{if(message==null||message.length()>250000)return false;
        if(hosting){JSONObject o=new JSONObject(message);String t=o.optString("type");if("world".equals(t)||"player".equals(t)||"hello".equals(t)||"sharedChest".equals(t)){for(Client target:clients)target.write(message);return true;}return false;}
        return activeClient!=null&&activeClient.write(message);
      }catch(Exception e){return false;}
    }
    @JavascriptInterface public boolean startGame(){if(!hosting||gameStarted)return false;gameStarted=true;broadcast("{\"type\":\"gameStart\"}");return true;}
    @JavascriptInterface public void disconnect(){if(hosting)closeRoom();if(activeClient!=null){activeClient.close();activeClient=null;}dispatch("{\"type\":\"disconnected\"}");}
  }
  private volatile ClientConnection activeClient;
  private class ClientConnection{
    final Socket socket;final BufferedWriter out;ClientConnection(Socket s,BufferedWriter w){socket=s;out=w;}
    boolean write(String m){try{synchronized(out){out.write(m);out.newLine();out.flush();}return true;}catch(Exception e){return false;}}
    void read(){try{BufferedReader in=new BufferedReader(new InputStreamReader(socket.getInputStream(),StandardCharsets.UTF_8));String l;while((l=in.readLine())!=null&&l.length()<250000)dispatch(l);}catch(Exception ignored){}finally{close();dispatch("{\"type\":\"disconnected\"}");}}
    void close(){try{socket.close();}catch(Exception ignored){}}
  }
  @Override protected void onDestroy(){closeRoom();if(activeClient!=null)activeClient.close();net.shutdownNow();if(multicastLock!=null&&multicastLock.isHeld())multicastLock.release();web=null;super.onDestroy();}
  @Override public void onBackPressed(){if(web!=null)web.evaluateJavascript("window.GroveboundHandleBack && window.GroveboundHandleBack()",null);else super.onBackPressed();}
}
