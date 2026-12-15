package com.sergio.grovebound;

import android.app.Activity;
import android.os.Bundle;
import android.webkit.JavascriptInterface;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import org.json.JSONObject;
import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.net.Inet4Address;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.NetworkInterface;
import java.net.ServerSocket;
import java.net.Socket;
import java.nio.charset.StandardCharsets;
import java.util.Enumeration;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

public class MainActivity extends Activity {
  private WebView web;
  private final ExecutorService net = Executors.newCachedThreadPool();
  private volatile ServerSocket server;
  private volatile Socket peer;
  private volatile BufferedWriter writer;
  private final Object writeLock = new Object();

  @Override public void onCreate(Bundle state) {
    super.onCreate(state);
    getWindow().getDecorView().setSystemUiVisibility(5894 | 1024 | 512 | 4096);
    web = new WebView(this);
    web.setBackgroundColor(0xFF0B120E);
    WebSettings settings = web.getSettings();
    settings.setJavaScriptEnabled(true);
    settings.setDomStorageEnabled(true);
    settings.setMediaPlaybackRequiresUserGesture(false);
    web.setWebViewClient(new WebViewClient());
    web.addJavascriptInterface(new LanBridge(), "GroveboundLan");
    setContentView(web);
    web.loadUrl("file:///android_asset/index.html");
  }

  private void dispatch(String message) {
    runOnUiThread(() -> {
      if (web != null) web.evaluateJavascript("window.GroveLan && window.GroveLan.receive(" + JSONObject.quote(message) + ")", null);
    });
  }

  private void closePeer() {
    try { if (peer != null) peer.close(); } catch (Exception ignored) {}
    peer = null; writer = null;
  }

  private String localAddress() {
    String fallback = null;
    try {
      Enumeration<NetworkInterface> interfaces = NetworkInterface.getNetworkInterfaces();
      while (interfaces.hasMoreElements()) {
        NetworkInterface ni = interfaces.nextElement();
        if (!ni.isUp() || ni.isLoopback()) continue;
        Enumeration<InetAddress> addresses = ni.getInetAddresses();
        while (addresses.hasMoreElements()) {
          InetAddress a = addresses.nextElement();
          if (!(a instanceof Inet4Address) || a.isLoopbackAddress()) continue;
          String ip = a.getHostAddress();
          String name = ni.getName().toLowerCase();
          if (name.contains("wlan") || name.contains("wifi")) return ip + ":47777";
          if (fallback == null) fallback = ip;
        }
      }
    } catch (Exception ignored) {}
    return fallback == null ? "IP no disponible: comprueba el Wi-Fi" : fallback + ":47777";
  }

  private void readPeer(Socket socket) {
    try (BufferedReader reader = new BufferedReader(new InputStreamReader(socket.getInputStream(), StandardCharsets.UTF_8))) {
      String line;
      while ((line = reader.readLine()) != null) {
        if (line.length() <= 250000) dispatch(line);
      }
    } catch (Exception ignored) {
    } finally {
      if (peer == socket) closePeer();
      dispatch("{\"type\":\"disconnected\"}");
    }
  }

  private class LanBridge {
    @JavascriptInterface public String startHost() {
      try {
        closePeer();
        if (server != null) server.close();
        server = new ServerSocket();
        server.setReuseAddress(true);
        server.bind(new InetSocketAddress(47777), 1);
        final ServerSocket listening = server;
        net.execute(() -> {
          try {
            Socket socket = listening.accept();
            peer = socket;
            writer = new BufferedWriter(new OutputStreamWriter(socket.getOutputStream(), StandardCharsets.UTF_8));
            dispatch("{\"type\":\"connected\"}");
            readPeer(socket);
          } catch (Exception e) { dispatch("{\"type\":\"disconnected\"}"); }
        });
        return localAddress();
      } catch (Exception e) { return "ERROR: " + e.getMessage(); }
    }

    @JavascriptInterface public String joinHost(String ip) {
      try {
        closePeer();
        Socket socket = new Socket();
        socket.connect(new InetSocketAddress(ip.trim(), 47777), 5000);
        peer = socket;
        writer = new BufferedWriter(new OutputStreamWriter(socket.getOutputStream(), StandardCharsets.UTF_8));
        net.execute(() -> readPeer(socket));
        dispatch("{\"type\":\"connected\"}");
        return "OK";
      } catch (Exception e) { return "ERROR: " + e.getMessage(); }
    }

    @JavascriptInterface public boolean send(String message) {
      try {
        if (message == null || message.length() > 250000 || writer == null) return false;
        synchronized (writeLock) { writer.write(message); writer.newLine(); writer.flush(); }
        return true;
      } catch (Exception e) { return false; }
    }

    @JavascriptInterface public void disconnect() {
      closePeer();
      try { if (server != null) server.close(); } catch (Exception ignored) {}
      server = null;
      dispatch("{\"type\":\"disconnected\"}");
    }
  }

  @Override protected void onDestroy() {
    try { if (peer != null) peer.close(); } catch (Exception ignored) {}
    try { if (server != null) server.close(); } catch (Exception ignored) {}
    net.shutdownNow();
    web = null;
    super.onDestroy();
  }

  @Override public void onBackPressed() {
    if (web != null) {
      web.evaluateJavascript("window.GroveboundHandleBack && window.GroveboundHandleBack()", null);
    } else {
      super.onBackPressed();
    }
  }
}