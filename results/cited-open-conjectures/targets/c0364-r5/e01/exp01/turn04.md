```python
from itertools import product
from functools import reduce, cache
from fractions import Fraction
from math import gcd, lcm
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def four(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1)
            for b in range(n-a+1) for c in range(n-a-b+1)]

def grid(t):
    return [a+b+c for j in range(t+1) for b in four(j)
            for a in four(t-j) for c in four(t-j)]

edges=[(i,j) for p,r in ((0,2),(0,4),(2,4))
       for i in (p,p+1) for j in (r,r+1)]
units=[tuple(int(i==j) for j in range(12)) for i in range(12)]
free=(0,1,2,4,5,6,7,8,9,10)

def forms(y,S):
    x=[[0]*6 for _ in range(6)]
    for (i,j),v in zip(edges,y):
        x[i][j]=v
    groups=[]
    for h,k in enumerate((1,3,5)):
        x[k-1][k]=S[h]-sum(x[i][j] for i in range(k) for j in range(k,6))
        groups.append([-x[k-1][k]])
    for i in range(5):
        groups.append([sum(x[k][i+1] for k in range(h+1))-sum(x[k][i] for k in range(h))
                       for h in range(i+1)])
        groups.append([sum(x[i][j:])-sum(x[i+1][j+1:]) for j in range(i+1,6)])
    return groups

def bitids(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n-=b

def rankmod(rows):
    piv={}
    for row in rows:
        a=[x%101 for x in row]
        for j in range(10):
            if a[j]:
                if j not in piv:
                    z=pow(a[j],-1,101)
                    piv[j]=[(v*z)%101 for v in a]
                    break
                z=a[j]
                a=[(v-z*w)%101 for v,w in zip(a,piv[j])]
    return len(piv)

def add(D,p,H):
    # For equal lattice masks, discard only systems contained in a weaker one.
    a=D.setdefault(p,[])
    if not any((h&H)==h for h in a):
        a[:]=[h for h in a if (h&H)!=H]
        a.append(H)

def run(t,seconds):
    start=monotonic()
    Y=grid(t)
    Z=(0,)*12
    U=(0,)*3
    base=forms(Z,U)
    der=[forms(Z,tuple(int(i==h) for i in range(3))) for h in range(3)]
    owner=[next(h for h in range(3) if any(der[h][j])) for j in range(len(base))]
    assert all(not any(der[h][j]) for j in range(len(base)) for h in range(3) if h!=owner[j])
    N=list(zip(*(sum(forms(y,U),[]) for y in units)))
    allp=(1<<len(Y))-1
    allH={}
    dirs={}
    HP=[]
    def plane(n,k):
        # Eliminate y[3],y[11] with the two fixed even-cut equations.
        w=tuple(n[i]-int(i<8)*n[3]-int(i>=4)*n[11] for i in free)
        rhs=k-t*(n[3]+n[11])
        key=w,rhs
        if key not in allH:
            g=reduce(gcd,w,0)
            assert g
            primitive=tuple(e//g for e in w)
            direction=dirs.setdefault(primitive,len(dirs))
            allH[key]=len(HP)
            HP.append((w,rhs,direction))
        return 1<<allH[key]
    baseH=0
    for e in units:
        baseH|=plane(tuple(-z for z in e),0)
    tab=[]
    D=0
    for n in N:
        vals=[sum(a*b for a,b in zip(n,y)) for y in Y]
        lo,hi=min(vals),max(vals)
        D=max(D,abs(lo),abs(hi))
        bounds={}
        H=0
        for k in reversed(range(lo,hi)):
            H|=plane(n,k)
            bounds[k]=(sum(1<<j for j,v in enumerate(vals) if v<=k),H)
        tab.append((lo,hi,bounds))
    cap=2*D+1
    J=[]
    off=0
    for g in base:
        J.append(range(off,off+len(g)))
        off+=len(g)
    local=[]
    for h in range(3):
        opts={}
        for S in range(cap+1):
            partial={allp:[0]}
            for j in range(len(base)):
                if owner[j]!=h: continue
                choices={}
                for gap in (range(1) if j<3 else range(D+S+1)):
                    p,H=allp,0
                    for i,c in zip(J[j],der[h][j]):
                        lo,hi,bounds=tab[i]
                        k=gap-S*c
                        if k<lo:
                            p=0
                            break
                        if k<hi:
                            b,K=bounds[k]
                            p&=b
                            H|=K
                    if p.bit_count()>=3: add(choices,p,H)
                nxt={}
                for p,HH in partial.items():
                    for b,KK in choices.items():
                        key=p&b
                        if key.bit_count()<3: continue
                        for H,K in product(HH,KK): add(nxt,key,H|K)
                partial=nxt
            for p,HH in partial.items():
                for H in HH: add(opts,p,H)
        local.append(opts)
    routes=defaultdict(list)
    for p,r in product(local[0],local[2]):
        u=p&r
        if u.bit_count()<3: continue
        for q in local[1]:
            z=u&q
            if z.bit_count()==3:
                routes[z].append((p,q,r))
    print("cuts",t,"cap",cap,"local maximal systems",[sum(map(len,d.values())) for d in local],
          "routes",sum(map(len,routes.values())),"three-array masks",len(routes),flush=True)
    cm=[{p:reduce(int.__and__,hs) for p,hs in d.items()} for d in local]
    eq=[]
    for y in Y:
        v=tuple(y[i] for i in free)
        eq.append(sum(1<<i for i,(w,k,_) in enumerate(HP) if sum(a*b for a,b in zip(w,v))==k))
    W=list(dirs)
    @cache
    def to_dirs(E):
        out=0
        for i in bitids(E): out|=1<<HP[i][2]
        return out
    @cache
    def forced_rank(B):
        rows=[W[i] for i in bitids(B)]
        r=rankmod(rows)
        if r<8: return r
        opp=set(rows)
        r0=rankmod(w for w in rows if tuple(-x for x in w) in opp)
        if r0>=8: return r0
        # Find positively balanced tight normals. Accept only an EXACT integer
        # balance and a rank lower bound certified over F_101.
        a=np.array(rows,dtype=float).T
        n=len(rows)
        lp=linprog([0]*n+[-1]*n,A_eq=np.hstack((a,a)),b_eq=np.zeros(10),
                   bounds=[(0,None)]*n+[(0,1)]*n,method="highs")
        assert lp.success
        v=[Fraction(float(x)).limit_denominator(100000) for x in lp.x[:n]+lp.x[n:]]
        den=lcm(*(x.denominator for x in v))
        coeff=[int(x*den) for x in v]
        assert min(coeff)>=0 and all(sum(k*w[i] for k,w in zip(coeff,rows))==0 for i in range(10))
        return rankmod(w for w,k in zip(rows,coeff) if k)
    def certified(H,E):
        return forced_rank(to_dirs((baseH|H)&E))>=8
    hist=Counter()
    unresolved=[]
    for z,paths in routes.items():
        I=list(bitids(z))
        E=reduce(int.__and__,(eq[i] for i in I))
        def common(path):
            p,q,r=path
            return cm[0][p]|cm[1][q]|cm[2][r]
        if certified(reduce(int.__and__,map(common,paths)),E):
            hist["shared across all paths"]+=1
            continue
        ok=True
        for path in paths:
            if certified(common(path),E): continue
            sets=[{H&E for H in d[p]} for d,p in zip(local,path)]
            if not all(certified(a|b|c,E) for a,b,c in product(*sets)):
                ok=False
                break
        if ok: hist["after splitting paths"]+=1
        else: unresolved.append(tuple(I))
        if monotonic()-start>seconds:
            print("budget reached",flush=True)
            break
    print("cuts",t,"dimension <=2 certificates",dict(hist),"unresolved tested",len(unresolved),
          "first unresolved",unresolved[:6],"direction sets checked",forced_rank.cache_info().currsize,
          "seconds",round(monotonic()-start,1),flush=True)

run(1,45)
run(2,225)
```
