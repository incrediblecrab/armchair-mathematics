```python
from itertools import product
from collections import Counter

# Condition on one active minimum-density derivative i.  Its support on
# its k relevant neighbours is one mark (k=3) or two (k=4).
# At a mark the value at i=0 is fixed across all exterior assignments.
def core(k, marks, vals):
    other=[a for a in range(1<<k) if a not in marks]
    M=sum(1<<a for a in marks)
    V=sum(v<<a for a,v in zip(marks,vals))
    out=[]
    for b in range(1<<len(other)):
        F=V+sum(((b>>p)&1)<<a for p,a in enumerate(other))
        G=F^M
        room=[]
        for a in range(1<<k):
            caps=[]
            for H in (F,G):
                h=H>>a&1
                d=((M>>a)&1)+sum(h^(H>>(a^(1<<t))&1) for t in range(k))
                caps.append((4 if h else 2)-d)
            room.append(min(caps))
        if min(room)>=0: out.append((F,room))
    return out

for k,t in [(3,0),(4,2),(4,3),(4,4)]:
    marks=[0] if not t else [0,(1<<t)-1]
    for vals in ([(0,)] if k==3 else [(0,0),(0,1)]):
        T=core(k,marks,vals)
        print(k,t,vals,len(T), 'possible patterns/maximum exterior sensitivity by core address')
        for a in range(1<<k):
            H=[max((r[a] for F,r in T if (F>>a&1)==v),default=-1) for v in (0,1)]
            print(tuple(H),end=" ")
        print()
```

