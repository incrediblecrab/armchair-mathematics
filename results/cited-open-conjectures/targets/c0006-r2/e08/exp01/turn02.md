```python
from pathlib import Path

script = Path("/tmp/mc4-ap9-edits-81sizlv5/experiment.py")
src = script.read_text()
old = '("variable",(1,2))'
assert src.count(old) == 1
src = src.replace(old, '("variable",(1,2,4,8))')
exec(compile(src, str(script), "exec"), {"__name__": "__main__", "__file__": str(script)})
```
