```python
from itertools import combinations
from functools import lru_cache

# The all-odd eight-mark case: a singleton of weight 3 through r-4
# already succeeds. Enumerate the surviving vectors exactly, modulo row permutations.
def all_odd(r):
    T, full = r+5, (1<<r)-1
    def safe(l,a,v):
        w=v.bit_count()
        b=T-l-w
        return not (b>=0 and b%2==0 and b//2<=r-w and (-a-b//2)%4<=w)
    vs={1<<i for i in range(r)} | {full} | {
        full^(1<<i)^(1<<j) for i,j in combinations(range(r),2)}
    cand=sorted((a,v) for a in range(4) for v in vs if safe(1,a,v))
    nodes=[0]*9
    def visit(path,C,subs,cuts):
        n=len(path)
        nodes[n]+=1
        if n==8:return path
        for i,(a,v) in enumerate(C):
            if (v>>1)&~v&~cuts:continue
            plus=[(l+1,(b+a)%4,u^v) for l,b,u in subs]
            NC=[(b,u) for b,u in C[i:] if all(safe(l+1,(b+c)%4,u^w)
                                                for l,c,w in plus)]
            ans=visit(path+[(v,a)],NC,subs+plus,cuts|(v^(v>>1)))
            if ans:return ans
    ans=visit([],cand,[(0,0,0)],0)
    print("q=4 all-odd r",r,"available",len(cand),"prefix counts",nodes,
          "obstruction",ans,flush=True)
for r in (7,15,23):
    all_odd(r)

# One-bit marks for q=8. Treat the first core pair as two additional
# labels. A label (v,a) has odd weight 2a-1 in C_{2q} and color 1^v.
# Need even-size choices in BOTH colors with weights totaling q mod 2q.
q=8
mod=2*q
mask=(1<<mod)-1
def rot(x,i):return ((x<<i)|(x>>(mod-i)))&mask
def levels(initial,top):
    out=[{initial}]
    for _ in range(top):
        out.append({x|rot(x,i) for x in out[-1] for i in range(1,mod,2)})
    return out
def evens(x):return sum(((x>>(2*i))&1)<<i for i in range(q))
def reflected_target(y):
    return sum(((y>>((q//2-i)%q))&1)<<i for i in range(q))
A=levels(1|2|(1<<(mod-1)),2*q-1) # core pair: -1,+1
B=levels(1,2*q-1)
for n in (2*q-2,2*q-1):
    bad=0
    bounds=[]
    for a in range(n+1):
        X={evens(x) for x in A[a]}
        Y={evens(y) for y in B[n-a]}
        bounds.append(min(x.bit_count() for x in X)+min(y.bit_count() for y in Y))
        bad+=sum(not(x&reflected_target(y)) for x in X for y in Y)
    print("q=8 one-bit marks",n,"bad distinct even-sumset pairs across splits",bad,
          "minimum combined cardinalities by split",bounds,flush=True)
```
