# Grovebound

**v1.2.1 beta** · Aventura pixel-art para Android y navegador.

## Créditos
- **Director y diseñador:** Brandon
- **Subdirector, gráficos y mantenimiento:** 𐔌Sergio—Dev
- **Compilación:** SergioOficial — Pixel-Studios

**Licencia privada.** La música, la historia y la dirección creativa pertenecen a Brandon. No se autoriza la redistribución sin permiso.

## Funciones de esta beta
- Juego original separado en HTML, CSS y JavaScript.
- Menú de créditos.
- Nombre de personaje editable y conservado en las partidas guardadas.
- APK Android en pantalla completa.
- Multijugador LAN experimental para dos dispositivos en la misma red Wi-Fi, puerto **47777**.
- El nombre del personaje se muestra sobre el avatar y se conserva en la partida.
- En LAN se muestra el personaje remoto con su nombre, apariencia y movimiento sincronizados.

## Pendiente del modo LAN
El modo LAN es experimental. La sincronización completa del mundo del creador, inventarios, botín, objetos soltados/recogidos, acciones de interacción y persistencia compartida todavía necesita integración y pruebas. Por ahora, el transporte local por el puerto 47777 y la representación del movimiento/ apariencia de ambos personajes están implementados; no se debe confundir con una cooperativa completa.

## Mapas
Los mapas actuales son generados por el motor Canvas desde JavaScript. Para separar bosque, cabaña, casa, aldea, cuevas y otras zonas sin duplicar el motor ni romper el guardado compartido, la siguiente separación técnica será en módulos de mapa dentro de `js/maps/`. Los archivos HTML independientes que se incorporen después se integrarán como pantallas/escenas según su contenido.

## Compilación Android
GitHub Actions valida los scripts, compila y verifica la firma de la APK de pruebas. La compilación beta actual usa la clave de depuración de Android; para distribución pública estable se configurará una clave privada de publicación.

[Ver compilaciones y descargar APK desde GitHub Actions](https://github.com/SergioOficial/Grovebound/actions)
