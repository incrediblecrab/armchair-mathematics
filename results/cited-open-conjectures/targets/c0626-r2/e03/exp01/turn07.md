```python
from itertools import product, combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

@lru_cache(None)
def even_patterns(a):
    rows = []
    for w in product(range(5), repeat=5):
        h,b,c,d,e = w
        for L in (4,12):
            # Variables (h,b,c,d,e,f,g,u,v) measure pairs; x,y,z modulo 4.
            rest = L-sum(w)
            if not 0 <= rest <= 16 or rest%4: continue
            for v in range(5):
                for u in range((-d-e-v)%4,5,4):
                    for g in range((-b-a*c-e-v)%4,5,4):
                        f=rest-u-v-g
                        if 0<=f<=4:
                            rows.append(tuple(2*k for k in w+(f,g,u,v)))
    return rows

def search(a, exceptional):
    # exceptional=None: all tag differences belong to {0,1}.
    # exceptional=i: all sites other than i monochrome, up to three extras at i.
    H = [list(range(7*i+1,7*i+8)) for i in range(9)]
    E = [([64+i] if exceptional is None else
          ([64,65,66] if exceptional==i else [])) for i in range(9)]
    cs=[[-h[j+1],h[j]] for h in H for j in range(6)]
    for h,e in zip(H,E):
        cs.extend([[-v,h[0]] for v in e])
        if len(e)==3: cs.append([-h[-1]]+[-v for v in e])
    cs.append([H[2][0]])
    enc=CardEnc.atleast(sum(H,[])+sum(E,[]),47,top_id=72,encoding=EncType.cardnetwrk)
    cs+=enc.clauses
    for w in even_patterns(a):
        choices=[]
        for i,k in enumerate(w):
            opt=[]
            for mask in range(1<<len(E[i])):
                r=k-mask.bit_count()
                if not 0<=r<=7:continue
                delta=0
                literals=[] if not r else [H[i][r-1]]
                for j,v in enumerate(E[i]):
                    if mask>>j&1:
                        delta ^= j+1
                        literals.append(v)
                opt.append((delta,literals))
            choices.append(opt)
        for combination in product(*choices):
            tx=0
            cl=[]
            for d,ls in combination:
                tx^=d
                cl.extend(-v for v in ls)
            if not tx: cs.append(cl)
    with Solver(name='cadical195',bootstrap_with=cs) as sl:
        sl.conf_budget(180000)
        t=monotonic()
        res=sl.solve_limited()
        if res:
            m=set(sl.get_model())
            res=[(sum(v in m for v in h),tuple(j+1 for j,v in enumerate(e) if v in m))
                 for h,e in zip(H,E)]
        print(a,exceptional,"clauses",len(cs),"result",res,"conflicts",sl.accum_stats()['conflicts'],
              "seconds",round(monotonic()-t,2),flush=True)

for a in (2,3,4):
    print("a",a,"even projected rows",len(even_patterns(a)),flush=True)
    for exc in (None,0,1,2,3,4,7,8):
        search(a,exc)
```
