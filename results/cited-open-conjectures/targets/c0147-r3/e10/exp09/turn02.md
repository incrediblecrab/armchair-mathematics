```python
from pathlib import Path

path = Path("/tmp/three_weyl_cdclpew_/weyl.py")
exec(compile(path.read_text(), str(path), "exec"))
for family, parameters in ((1, range(3, 7)), (2, range(4, 7)), (3, range(5))):
    for parameter in parameters:
        solve(family, parameter)
```
