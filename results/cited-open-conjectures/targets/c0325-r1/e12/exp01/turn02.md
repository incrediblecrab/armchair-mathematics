```python
from pathlib import Path
import subprocess, sys
w = Path("anchor811_kz8em0gi")
src = w / "types.py"
dst = w / "redtypes811.py"
if src.exists():
    src.rename(dst)
assert dst.is_file()
subprocess.run([sys.executable, "-u", str(dst)], check=True)
```
