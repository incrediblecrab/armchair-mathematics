```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start=time.monotonic()
def tableaux(a,b,c,cap):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [],[]
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    lookup={p:t for t,p in enumerate(cells)}
    top=[lookup.get((i-1,j),-1) for i,j in cells]
    right=[lookup.get((i,j+1),-1) for i,j in cells]
    hi=[min(i,len(b)-1) for i,j in cells]
    used=[0]*len(b)
    word=[0]*len(cells)
    out=[]
    def visit(t):
        if t==len(cells):
            out.append(tuple(word))
            return len(out)==cap
        lower=word[top[t]]+1 if top[t]>=0 else 0
        upper=min(hi[t],word[right[t]]) if right[t]>=0 else hi[t]
        for j in range(lower,upper+1):
            if used[j]>=b[j] or (j and used[j]>=used[j-1]):
                continue
            used[j]+=1
            word[t]=j
            if visit(t+1):
                return True
            used[j]-=1
        return False
    visit(0)
    return cells,out

def horns():
    R=[]
    for r in range(1,7):
        S=list(combinations(range(7),r))
        p={I:tuple(reversed([u-i for i,u in enumerate(I)])) for I in S}
        h={I:tuple(7*sum(i<k for i in I)-r*k for k in range(1,7)) for I in S}
        for I,J,K in product(S,repeat=3):
            if sum(p[I])+sum(p[J])==sum(p[K]) and len(tableaux(p[I],p[J],p[K],2)[1])==1:
                R.append(h[I]+h[J]+h[tuple(6-i for i in reversed(K))])
    return np.array(R,dtype=np.int16)
F=horns()
assert len(F)==2042

sites=[(i,j) for i in range(8) for j in range(8-i)]
ix={a:i for i,a in enumerate(sites)}
inside=[ix[i,j] for i,j in sites if min(i,j,7-i-j)>0]
rh=[]
for (u,v),(s,t) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in sites:
        Q=[(i+u,j+v),(i+s,j+t),(i,j),(i+u+s,j+v+t)]
        if all(a in ix for a in Q):
            rh.append([ix[a] for a in Q])
rh=np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
A=slack(np.eye(len(sites),dtype=int)[:,inside])
def boundary(g):
    a,b,h=[tuple(np.cumsum(np.r_[r,0][::-1])[::-1].tolist()) for r in g.reshape(3,6)]
    t=sum(a)+sum(b)+sum(h)
    assert t%7==0
    c=tuple(t//7-i for i in reversed(h))
    h=np.zeros(len(sites),dtype=int)
    for k in range(8):
        h[ix[k,0]]=sum(a[:k])
        h[ix[0,k]]=sum(c[:k])
        h[ix[7-k,k]]=sum(a)+sum(b[:k])
    return (a,b,c),slack(h)
def hives(w,B,cap):
    cells,words=tableaux(*w,cap)
    rows=[i for i,j in cells]
    la=np.r_[0,np.cumsum(w[0])]
    pts=[]
    for word in words:
        M=np.zeros((8,8),dtype=int)
        np.add.at(M,(np.array(rows,dtype=int)+1,np.array(word,dtype=int)+1),1)
        M=M.cumsum(axis=0).cumsum(axis=1)
        h=np.array([la[u+v]+M[u+v,v] for u,v in sites])
        assert (slack(h)>=0).all() and np.array_equal(slack(h),A@h[inside]+B)
        pts.append(tuple(h[inside].tolist()))
    assert len(pts)==len(set(pts))
    return pts

def rat(x):
    v=[Fraction(float(t)).limit_denominator(100000) for t in x]
    q=lcm(*(t.denominator for t in v))
    return np.array([int(t*q) for t in v],dtype=np.int64),q
def actual_hull(B):
    m,p=A.shape
    sol=linprog(np.r_[np.zeros(p+1),-np.ones(m)],
                A_ub=np.column_stack((-A,-B,np.eye(m))),b_ub=np.zeros(m),
                bounds=[(None,None)]*p+[(1,None)]+[(0,1)]*m)
    assert sol.success
    v,q=rat(sol.x[:p+1])
    y,_=rat(-sol.ineqlin.marginals)
    h,t=v[:p],int(v[p])
    s=A@h+t*B
    assert t>=q and s.min()>=0 and y.min()>=0
    assert not (y@A).any() and y@B==0 and np.array_equal(y>0,s==0)
    T=np.flatnonzero(s==0)
    E=sp.Matrix(A[T].tolist()) if len(T) else sp.zeros(0,p)
    N=E.nullspace()
    vs=[(t,tuple(h.tolist()))]
    for v in N[:3]:
        q=lcm(*(int(x.q) for x in v))
        j=np.array(q*v,dtype=np.int64).ravel()
        k=1+int(abs(A@j).max())
        u=k*h+j
        assert (A@u+k*t*B>=0).all()
        vs.append((k*t,tuple(u.tolist())))
    return len(N),vs

def dual(m):
    return int(f'{m:06b}'[::-1],2)
def cost(m):
    t=[0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum((b-a)*(b-a-1)//2 for a,b in zip(t,t[1:]))
cs=[cost(m) for m in range(64)]
pats={d:[] for d in range(4,16)}
for p in combinations_with_replacement(range(1,64),3):
    d=15-sum(cs[m] for m in p)
    if d>=4 and p<=tuple(sorted(map(dual,p))):
        pats[d].append(p)

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder='little').tobytes(),'little')
# A minuscule triple with i+j+k=7 or 14 has coefficient one, with zero
# allowed for a missing weight. Certify every generator independently.
gens=[]
for col in product(range(7),repeat=3):
    if sum(col) not in (7,14):
        continue
    ids=tuple(6*i+a-1 for i,a in enumerate(col) if a)
    g=np.zeros(18,dtype=np.int16)
    g[list(ids)]=1
    h=F@g
    assert h.min()>=0 and not (h%7).any()
    w,B=boundary(g)
    assert len(hives(w,B,2))==1
    demands=tuple(bits(h>=a) for a in range(7,int(h.max())+1,7))
    gens.append((ids,sum(1<<i for i in ids),demands))
gens.sort(key=lambda z:(len(z[2]),len(z[0])))
mh=max(len(v[2]) for v in gens)

@lru_cache(None)
def boosts(weights,e):
    return np.array([a for a in combinations_with_replacement(range(len(weights)),e)
                     if (sum(weights)+sum(weights[i] for i in a))%7==0],
                    dtype=np.int16).reshape((-1,e)) if e else (
                        np.empty((1 if sum(weights)%7==0 else 0,0),dtype=np.int16))
def canonical(m):
    return min(tuple(sorted(m)),tuple(sorted(map(dual,m))))

# Induction order: increasing excess e=sum(gap-1 over positive gaps),
# then increasing d. Subtracting a generator never increases e. If it
# preserves e it erases at least one cut and strictly decreases d.
# When the new d is three, the previous unbounded certificate applies.
def scan(e,deadline):
    stats=Counter()
    bydim={}
    examples={}
    hardest=None
    for d,patterns in pats.items():
        local=Counter()
        for pat in patterns:
            if time.monotonic()>deadline:
                bydim[d]=dict(local)
                return False,None,stats,bydim,examples,hardest
            stats['patterns']+=1
            pos=tuple(6*i+j for i,m in enumerate(pat) for j in range(6) if m>>j&1)
            wt=tuple(j%6+1 for j in pos)
            X=boosts(wt,e)
            if not len(X):
                continue
            Q=F[:,pos]
            base=Q.sum(axis=1,dtype=np.int16)
            if (base+e*Q.max(axis=1)<=0).any():
                continue
            # Only rows capable of losing strictness need to be evaluated
            # on all candidates. Compute full slacks only for survivors.
            crit=base+e*Q.min(axis=1)<=0
            S0=base[crit,None]
            Z=Q[crit]
            for j in range(e):
                S0=S0+Z[:,X[:,j]]
            good=X[(S0>0).all(axis=0)] if e else X
            if not len(good):
                continue
            mask=pat[0]|(pat[1]<<6)|(pat[2]<<12)
            candidates=[v for v in gens if (v[1]&mask)==v[1]]
            eligible={}
            for row in good:
                g=np.array([(mask>>i)&1 for i in range(18)],dtype=np.int16)
                for i in row:
                    g[pos[int(i)]]+=1
                S=F@g
                assert (S>0).all() and not (S%7).any()
                stats['strict']+=1
                local['strict']+=1
                more=sum(1<<pos[int(i)] for i in set(map(int,row)))
                if more not in eligible:
                    options=[]
                    for ids,gm,dem in candidates:
                        m=mask&~(gm&~more)
                        mp=(m&63,(m>>6)&63,m>>12)
                        dd=15-sum(cs[v] for v in mp)
                        if dd>=3:
                            options.append((ids,gm,dem,dd))
                    eligible[more]=options
                bad=tuple(bits(S<=7*i) for i in range(1,mh+1))
                pred=next((v for v in eligible[more]
                           if not any(a&b for a,b in zip(v[2],bad))),None)
                if pred:
                    ids,gm,dem,dd=pred
                    s=g.copy()
                    s[list(ids)]-=1
                    assert (F@s>0).all() and s.min()>=0
                    ee=int(s.sum()-np.count_nonzero(s))
                    assert ee<e or dd<d
                    stats['by_strict_semigroup_predecessor']+=1
                    local['translated']+=1
                    if 'translate' not in examples:
                        examples['translate']=(pat,d,boundary(s)[0],boundary(g)[0],dd)
                    continue
                w,B=boundary(g)
                t0=time.monotonic()
                pts=hives(w,B,4)
                elapsed=time.monotonic()-t0
                if hardest is None or elapsed>hardest[0]:
                    hardest=(round(elapsed,6),pat,w)
                stats['direct_capped_'+str(len(pts))]+=1
                local['direct']+=1
                if len(pts)<4:
                    adim,vs=actual_hull(B)
                    return False,(pat,w,pts,adim,vs),stats,bydim,examples,hardest
                if 'seed' not in examples:
                    adim,_=actual_hull(B)
                    assert adim==d
                    examples['seed']=(pat,w,adim,pts)
        bydim[d]=dict(local)
    return True,None,stats,bydim,examples,hardest

print('Rank seven, higher-dimensional repeated-part patterns:',{d:len(p) for d,p in pats.items()},
      'exact minuscule semigroup generators',len(gens),flush=True)
for e in range(6):
    if time.monotonic()-start>252:
        break
    done,hit,stats,bydim,examples,hardest=scan(e,start+276)
    print('excess',e,'completed',done,'stats',dict(stats),'by dimension',bydim,
          'example certificates',examples if e==0 or hit else {},
          'slowest direct seed',hardest,'small fiber',hit,
          'elapsed',round(time.monotonic()-start,1),flush=True)
    if not done:
        break
```
