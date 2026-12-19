```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import random
from pysat.solvers import Minisat22

def formula(n,a,b):
    clauses=[]
    E=[[0]*n for _ in range(n)]
    top=0
    for i,j in combinations(range(n),2):
        top+=1
        E[i][j]=E[j][i]=top

    # L and R describe paths starting at the left/right endpoint of an
    # interval. Either skip the opposite endpoint, or use its red edge.
    L=R={}
    for k in range(2,a+1):
        l,r={},{}
        for width in range(k-1,n):
            for i in range(n-width):
                j=i+width
                for new,old,inner in ((l,l.get((i,j-1)),R.get((i+1,j))),
                                      (r,r.get((i+1,j)),L.get((i,j-1)))):
                    term=[E[i][j]]
                    if k>2:
                        assert inner is not None
                        term.append(-inner)
                    if k==a:
                        clauses.append(term)
                    else:
                        top+=1
                        new[i,j]=top
                        clauses.append(term+[top])
                        if old is not None:
                            clauses.append([-old,top])
        L,R=l,r

    # Factor ALL sorted b-subset perimeter clauses, without any restriction
    # on the number of tile crossings. P[i,h] denotes a blue prefix with
    # fixed first/last vertices; the final step tests the extreme edge too.
    P={(i,j):E[i][j] for i,j in combinations(range(n),2)}
    for k in range(3,b+1):
        Q={}
        for i in range(n):
            for j in range(i+k-1,n):
                if k==b:
                    result=-E[i][j]
                else:
                    top+=1
                    result=Q[i,j]=top
                for h in range(i+k-2,j):
                    clauses.append([-P[i,h],-E[h][j],result])
        P=Q
    return E,clauses

def certificate(B,a,b):
    n=len(B)
    @lru_cache(None)
    def f(i,j,k):
        if not B[i][j]:
            if k==2: return 1
            return sum(f(j,t,k-1) for t in range(min(i,j)+1,max(i,j)))
        return 0
    e=list(combinations(range(n),2))
    return (sum(f(i,j,a) for i,j in e),sum(f(j,i,a) for i,j in e),
            sum(all(B[s[h-1]][s[h]] for h in range(b))
                for s in combinations(range(n),b)))

rng=random.Random(470640)
V,C=formula(7,5,4)
with Minisat22(bootstrap_with=C) as check:
    for _ in range(120):
        B=[[False]*7 for _ in range(7)]
        asm=[]
        for i,j in combinations(range(7),2):
            B[i][j]=B[j][i]=bool(rng.randrange(2))
            asm.append(V[i][j] if B[i][j] else -V[i][j])
        assert check.solve(assumptions=asm)==(certificate(B,5,4)==(0,0,0))

n=20
masks=[[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]]
B=[[False]*n for _ in range(n)]
for u,v in combinations(range(n),2):
    i,x=divmod(u,5)
    j,y=divmod(v,5)
    if i==j:
        z=False
    elif j==i+1:
        z=bool(masks[i][x]>>y & 1)
    elif (i,j)==(0,3):
        reach=1<<x
        for rows in masks:
            new=0
            for k in range(5):
                if reach>>k & 1: new|=rows[k]
            reach=new
        z=not (reach>>y & 1)
    else:
        z=True
    B[u][v]=B[v][u]=z
assert certificate(B,7,4)==(0,0,0)
E,C=formula(40,10,5)

def layout(word,d,e):
    t=(iter(range(20)[::d]),iter(range(20,40)[::e]))
    return tuple(next(t[c]) for c in word)

def sym(p):
    q=tuple((u+20)%40 for u in p)
    return min(p,p[::-1],q,q[::-1])

def structured():
    words=[[0]*20+[1]*20]
    words += [[0]*i+[1]*20+[0]*(20-i) for i in range(1,20)]
    words += [[0]*i+[1]*j+[0]*(20-i)+[1]*(20-j)
              for i,j in product(range(1,20),repeat=2)]
    out=[(str(1+sum(x!=y for x,y in zip(w,w[1:])))+" runs",layout(w,d,e))
         for w in words for d,e in product((1,-1),repeat=2)]
    rng.shuffle(out)
    return out

def mixed():
    out=[]
    for h in range(420):
        if h<20:
            k=1+h//4
            w=[]
            for j in range(0,20,k):
                w += [0]*min(k,20-j)+[1]*min(k,20-j)
        elif h<210:
            t=3+rng.randrange(4)
            x=[0]+sorted(rng.sample(range(1,20),t-1))+[20]
            y=[0]+sorted(rng.sample(range(1,20),t-1))+[20]
            w=[]
            for j in range(t):
                w += [0]*(x[j+1]-x[j])+[1]*(y[j+1]-y[j])
        else:
            w=[0]*20+[1]*20
            rng.shuffle(w)
        d,e=list(product((1,-1),repeat=2))[h%4]
        out.append(("many runs",layout(w,d,e)))
    return out

def main():
    start=monotonic()
    memo={}
    for phase,jobs,limit in [('noncontiguous sample',mixed(),66),
                             ('up to four runs',structured(),271)]:
        cnt=Counter()
        solved=0
        with Minisat22(bootstrap_with=C) as s:
            for tag,p0 in jobs:
                if monotonic()-start>limit: break
                p=sym(p0)
                status=memo.get(p)
                if status is None or status=='budget':
                    asm=[]
                    for i,j in combinations(range(40),2):
                        u,v=p[i],p[j]
                        if u//20==v//20:
                            asm.append(E[i][j] if B[u%20][v%20] else -E[i][j])
                    s.conf_budget(3500 if status is None else 12000)
                    ok=s.solve_limited(assumptions=asm)
                    if ok is True:
                        pos=set(s.get_model())
                        M=[[i!=j and E[i][j] in pos for j in range(40)] for i in range(40)]
                        cert=certificate(M,10,5)
                        assert cert==(0,0,0)
                        print("WITNESS (10,5,40), final tile labels",p,
                              "blue masks in final order",
                              [sum(1<<j for j,z in enumerate(row) if z) for row in M],
                              "certificate",cert,flush=True)
                        return
                    status=memo[p]='UNSAT' if ok is False else 'budget'
                    solved+=1
                cnt[tag,status]+=1
        print(phase,"layout results",sorted(cnt.items()),"unattempted",
              len(jobs)-sum(cnt.values()),"solver calls",solved,
              "elapsed",round(monotonic()-start,1),flush=True)
    print("distinct up to tile exchange and whole-order reflection",dict(Counter(memo.values())))
main()
```
