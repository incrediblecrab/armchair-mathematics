```python
import subprocess
import sys
from pathlib import Path

runner = Path("/tmp/egz_caps_t1inyluo/search.py")
assert runner.is_file(), "The saved exact-search runner is unavailable."
# Orbits 0 through 35005 were closed; 35006 was not certified.
subprocess.run(
    [sys.executable, "-u", str(runner), "8", "14", "35006", "280"],
    check=True,
)
```
