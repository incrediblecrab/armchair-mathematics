```python
from itertools import product
from functools import lru_cache

# Independent rank certificate for the decisive cover over K=Q(D), D²=-2.
# Test the two isogeny descent quartics directly, keeping any undecided
# disk. A rejection includes the maximum uniformizer precision needed.
Z, U, D = (0,0), (1,0), (0,1)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def mul(x,y): return x[0]*y[0]-2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def norm(x): return x[0]**2+2*x[1]**2
def quo(x,y):
    a,b=mul(x,(y[0],-y[1]))
    n=norm(y)
    assert a%n==b%n==0
    return a//n,b//n

places=[(2,D),(3,(1,1)),(3,(1,-1)),(13,(13,0)),
        (17,(3,2)),(17,(3,-2)),(53,(53,0))]
dyadic_squares={(a*a-2*b*b & 7,2*a*b & 7)
                for a,b in product(range(8),repeat=2) if a%2}
@lru_cache(None)
def digits(p,pi):
    return tuple((a,0) for a in range(p)) if pi[1] else tuple(product(range(p),repeat=2))

def angular(x,p,pi):
    v=0
    while True:
        if p==2:
            unit=x[0]%2
        elif pi[1]:
            unit=(x[0]-x[1]*pi[0]*pow(pi[1],-1,p))%p
        else:
            unit=norm(x)%p
        if unit: break
        x=quo(x,pi); v+=1
    square=(tuple(a%8 for a in x) in dyadic_squares if p==2
            else pow(unit,(p-1)//2,p)==1)
    return v,not(v%2) and square

def local(d,A,B,p,pi):
    c=quo((B,0),d)
    reps=digits(p,pi)
    depth=0
    for a,b,initial in [(d,c,reps),(c,d,(Z,))]:
        stack=[(x,pi,1) for x in initial]
        visits=0
        while stack:
            x,m,k=stack.pop()
            depth=max(depth,k)
            visits+=1
            q=mul(x,x)
            f=add(mul(add(mul(a,q),A),q),b)
            if f==Z: return True,depth
            val,sq=angular(f,p,pi)
            if sq: return True,depth
            if k>=val+(5 if p==2 else 1): continue
            if k>=12 or visits+len(stack)+len(reps)>50000:
                return True,depth
            mp=mul(m,pi)
            stack.extend((add(x,mul(m,r)),mp,k+1) for r in reps)
    return False,depth

sizes=[]
for A,B in [((0,-631),-199121),((0,1262),162)]:
    gens=[(-1,0)]+[pi for p,pi in places if B%p==0]
    ds=[U]
    for g in gens: ds += [mul(d,g) for d in ds]
    print("model (A,B)",A,B,"global squareclass generators",gens,flush=True)
    for p,pi in places:
        before=len(ds)
        keep=[]
        depths=[]
        for d in ds:
            ok,k=local(d,A,B,p,pi)
            if ok: keep.append(d)
            else: depths.append(k)
        ds=keep
        if depths:
            print("  uniformizer",pi,"classes",before,"->",len(ds),
                  "greatest precision among exclusions",max(depths),flush=True)
    print("  surviving representatives a+b*D:",sorted(ds),flush=True)
    sizes.append(len(ds))
assert sizes==[4,2]
print("rank upper bound = log2(4*2)-2 = 1")
```
