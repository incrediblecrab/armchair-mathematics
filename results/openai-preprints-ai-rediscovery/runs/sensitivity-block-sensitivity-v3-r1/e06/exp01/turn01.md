```python
from itertools import product
profiles = []
for a in range(6):
    for d in range(27-a):
        for e in range(27-a-d):
            for h in range(27-a-d-e):
                t = 26-a-d-e-h
                if a+2*d+3*e+4*h+5*t == 60 and d <= [22,20,18,16,13,10][a]:
                    profiles.append((a,d,e,h,t))
print(len(profiles))
for a in range(6):
    print(a,[p[1:] for p in profiles if p[0]==a])
```
