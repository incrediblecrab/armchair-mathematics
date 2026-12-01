```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
print(list(Path.cwd().glob('*.py')))
from dualc import *
for fs in [(('U',3,4),),(('P',5,4),),(('P',3,2),('P',3,19))]:
    r=min(5,sum(f[1] for f in fs)); h=H(fs,r); print(fs,h,gamma(h),quality(gamma(h)))
```
