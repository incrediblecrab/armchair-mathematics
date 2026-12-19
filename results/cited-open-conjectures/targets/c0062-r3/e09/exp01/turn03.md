```python
from pathlib import Path
import importlib.util

path = Path("/tmp/rectangle-ct-1z8qd01x/scan.py")
spec = importlib.util.spec_from_file_location("rectangle_scan", path)
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)
scan.batch(11, 20)
```
