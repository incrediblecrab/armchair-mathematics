```python
from pathlib import Path
import os,sys
print(os.getcwd(),sys.path[:4],list(Path.cwd().glob('*'))[:40],list(Path(__file__).parent.glob('*'))[:40])
```
