```python
from pathlib import Path
import runpy
print(Path.cwd(),list(Path.cwd().glob('*.py')))
if Path('dualsearch.py').exists():
 globals().update({k:v for k,v in runpy.run_path('dualsearch.py').items() if not k.startswith('__')})
 for M in [K(5),P(6,2),T(3,B(4)),C(4,S(B(2),P(3,2)))]:
  print(M,FH(M)[1],gamma(FH(M)[1]),check(M))
 for r in range(5,16):
  print(r,[(M[0],round(check(M),4)) for M in [B(r),P(r,2),P(r,101),K(r),T(r,B(2*r)),T(r,B(r*r))]])
```
