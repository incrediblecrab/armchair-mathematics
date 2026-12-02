```python
from pathlib import Path
import subprocess

search = Path("/tmp/rim_shell_064o61cj/search")
subprocess.run([str(search), "6", "10000", "260"], check=True, timeout=285)
```
