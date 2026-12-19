```python
from cutprof_search import run

for k in range(5, 11):
    run(4, k, 12)
for k, seconds in [(5, 85), (6, 40), (7, 24), (8, 24), (14, 24)]:
    run(5, k, seconds)
```
