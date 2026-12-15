# Mapas de Grovebound

Los mapas actuales no son documentos HTML independientes: son escenas Canvas construidas por funciones JavaScript y comparten colisiones, entidades, cámara, inventario y guardado.

Para dividirlos sin duplicar el motor, los módulos se organizarán en `js/maps/`:
- `forest.js`: bosque principal y sus accesos.
- `cabin.js`: cabaña inicial.
- `house.js`: interiores de las casas.
- `village.js`: aldea y Gran Roble.
- Los demás módulos se añadirán al identificar y extraer sus generadores originales.

Los HTML independientes que el director suba (por ejemplo `mapa1.html` o `casa.html`) se revisarán antes de integrarlos. No se convierten automáticamente en escenas porque podrían depender de IDs, variables y funciones del motor original.
