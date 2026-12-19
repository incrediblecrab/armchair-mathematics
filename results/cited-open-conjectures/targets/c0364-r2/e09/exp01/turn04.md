```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd

def grid(n):
    P=[(i,j) for i in range(n+1) for j in range(n+1-i)]
    I=[(i,j) for i,j in P if i*j*(n-i-j)]
    ix={p:k+1 for k,p in enumerate(I)}
    V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
    E={}; R=[]
    for p in P:
        around=[(p[0]+u,p[1]+v) for u,v in V]
        for k,q in enumerate(around[:3]):
            x,y=around[k-1],around[k+1]
            if q in P and x in P and y in P:
                E[p,q]=E[q,p]=1<<len(R)
                R.append(tuple(ix.get(t,0) for t in (p,q,x,y)))
    paths=[[(t,0) for t in range(n+1)],[(n-t,t) for t in range(n+1)],[(0,n-t) for t in range(n+1)]]
    bd=[[sum(E.get((p,(p[0]+x,p[1]+y)),0) for x,y in V) for p in path[1:-1]] for path in paths]
    adj=defaultdict(list)
    for p in I:
        es=[E[p,(p[0]+x,p[1]+y)] for x,y in V]
        for j in range(6):
            a,b,c=es[j],es[(j+1)%6],es[(j+3)%6]|es[(j+4)%6]
            adj[a].append((b,c)); adj[b].append((a,c))
    def close(s,new=None):
        todo=s if new is None else new & ~s
        s|=todo
        while todo:
            b=todo&-todo; todo-=b
            for a,c in adj[b]:
                if s&a:
                    t=c&~s; todo|=t; s|=t
        return s
    def bits(s):
        while s:
            b=s&-s; s-=b
            yield b.bit_length()-1
    def kernel(s):
        # First use equalities of the form h_i=h_j. The remaining small
        # equality matrix is killed by unimodular column operations.
        par=list(range(1+len(I)))
        def root(i):
            while par[i]!=i: par[i]=par[par[i]]; i=par[i]
            return i
        rem=[R[j] for j in bits(s)]
        while True:
            new=[]; changed=False
            for rr in rem:
                a,b,c,d=map(root,rr)
                if a==c or b==d: u,v=(b,d) if a==c else (a,c)
                elif a==d or b==c: u,v=(b,c) if a==d else (a,d)
                elif a==b and c==d: u,v=a,c
                else: new.append((a,b,c,d)); continue
                if u!=v: par[max(u,v)]=min(u,v); changed=True
            rem=new
            if not changed: break
        ids=[root(i) for i in range(len(par))]
        keys=sorted(set(ids)); idx={k:i for i,k in enumerate(keys)}
        k=len(keys)-1
        H=[[int(t==j) for j in range(1,k+1)] for t in range(k+1)]
        def eq(rr):
            a,b,c,d=[H[idx[ids[i]]] for i in rr]
            return [x+y-z-w for x,y,z,w in zip(a,b,c,d)]
        for rr in rem:
            v=eq(rr)
            while sum(t!=0 for t in v)>1:
                u=min((i for i in range(len(v)) if v[i]),key=lambda i:abs(v[i]))
                for i in range(len(v)):
                    if i==u or not v[i]: continue
                    q=v[i]//v[u]
                    if q:
                        v[i]-=q*v[u]
                        for h in H: h[i]-=q*h[u]
            if any(v):
                u=next(i for i,t in enumerate(v) if t)
                for h in H: h.pop(u)
        if len(H[0])!=3: return len(H[0]),None
        return 3,tuple(tuple(eq(r)) for r in R)
    return I,bd,close,kernel

def det(a,b,c):
    x,y,z=a; u,v,w=b; p,q,r=c
    return (y*w-z*v)*p+(z*u-x*w)*q+(x*v-y*u)*r

@lru_cache(None)
def md(F): return max((abs(det(a,b,c)) for a,b,c in combinations(F,3)),default=0)

def run(n):
    I,bd,close,kernel=grid(n)
    M=range(1<<(n-1))
    rev=[int(f'{m:0{n-1}b}'[::-1],2) for m in M]
    cod=[]; top=[]; by=defaultdict(list)
    for m in M:
        cut=[0]+[k for k in range(1,n) if m>>(k-1)&1]+[n]
        lens=[b-a for a,b in zip(cut,cut[1:])]
        cod.append(sum(k*(k-1)//2 for k in lens)); top.append(max(lens)); by[cod[-1]].append(m)
    base=[[close(sum(e for j,e in enumerate(B) if not m>>j&1)) for m in M] for B in bd]
    def canon(p):
        a,b,c=p; x,y,z=map(rev.__getitem__,p)
        return min((a,b,c),(b,c,a),(c,a,b),(z,y,x),(y,x,z),(x,z,y))
    hist=Counter(); cls=defaultdict(list); sing=Counter()
    for a,b in product(M,repeat=2):
        for c in by[len(I)-3-cod[a]-cod[b]]:
            p=(a,b,c)
            if p!=canon(p): continue
            if max(top[a]+top[b],top[b]+top[c],top[c]+top[a])>n:
                sing['large multiplicity intersection']+=1; continue
            s=close(base[0][a]|base[1][b]|base[2][c])
            d,rows=kernel(s); key=min(p,canon(tuple(rev[m] for m in p)))
            if d!=3:
                hist[d,None]+=1; cls[key].append((d,None,p)); continue
            forms=tuple(sorted({max(a,tuple(-v for v in a)) for a in rows if any(a)}))
            h=md(forms)
            hist[3,h]+=1; cls[key].append((d,h,p))
    print("rank",n,"excluded by pair",sing,"D3 (kernel dimension,max determinant)",sorted(hist.items()))
    best=Counter(); examples={}
    for key,vals in cls.items():
        h=min((h for d,h,p in vals if d==3),default=0)
        best[h]+=1; examples.setdefault(h,(key,vals))
    print("LR classes using either orientation (0 = neither has kernel dimension 3)",sorted(best.items()))
    print("sample nonunimodular classes",[(h,examples[h]) for h in sorted(best) if h>1])
for n in (7,8): run(n)
```
