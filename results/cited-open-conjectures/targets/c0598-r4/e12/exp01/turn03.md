```python
from pathlib import Path
lib=Path("/tmp/c6relay_3k9df32h/relay.py")
exec(lib.read_text())
from time import monotonic
start=monotonic()
def choices(A,on,off):
    for i,z in enumerate(A):
        if not (1<<i)&(on|off) and z&on==on and not z&off:
            yield A,i
    for z in masks(A):
        if z&on==on and not z&off:
            yield add(A,z),len(A)

def component(A,v,r):
    seen=1<<r
    avail=((1<<len(A))-1)&~(A[v]|1<<v)
    assert seen&avail
    while True:
        t=seen|reduce(or_,(A[i] for i in bits(seen)),0)&avail
        if t==seen: return t
        seen=t

def split(A,v,x,y,r):
    H=component(A,v,r)
    return ((H&A[x]&~A[y]).bit_count(),(H&A[y]&~A[x]).bit_count())

def doubles():
    for vm in (35,19,51):
        base=add(cycle,vm)
        for qm in masks(base):
            if qm&75!=9: continue
            A=add(base,qm)
            # q=7 sees y,r and misses v,x. Orient the other relay as x,y,q,r,S,T.
            for B,S in choices(A,1<<3,3|1<<7):
                for C,T in choices(B,1<<S|1<<1,1|1<<7|1<<3):
                    yield C,(vm,qm,S,T)

out=Counter()
patterns=Counter()
eg={}
for A,(vm,q,S,T) in doubles():
    u=split(A,6,1,0,3)
    rot=tuple(split(A,*z) for z in ((1,0,2,4),(2,1,3,5),(0,1,7,S),(7,0,3,T)))
    out[vm,len(A)]+=1
    patterns[u]+=1
    eg.setdefault((vm,len(A)),(A,S,T))
print("paired rooted extensions by v-mask/order",sorted(out.items()))
print("original guaranteed splits",sorted(patterns.items()),"generation seconds",round(monotonic()-start,2))
for k,(A,S,T) in eg.items():
    tick=monotonic()
    G=Game(A)
    W,h=G.delete(watch=watch+(((1,0,7),S),((0,7,3),T)))
    print("sample",k,"types",len(G.Z),"joint",h,
          "rotated named splits",[split(A,*z) for z in ((1,0,2,4),(2,1,3,5),(0,1,7,S),(7,0,3,T))],
          "seconds",round(monotonic()-tick,2),flush=True)
```
