```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

def bits(s):
    while s:
        x=s&-s
        yield x.bit_length()-1
        s-=x

@lru_cache(None)
def flats(n,T):
    return T+tuple(t for i,j in combinations(range(n),2) for t in [(1<<i)|(1<<j)]
                   if all(t&f!=t for f in T))

def match(F,j=0,u=0,g=0):
    yield g,u
    for i in range(j,len(F)):
        if not u&F[i]:
            yield from match(F,i+1,u|F[i],g|(1<<i))

def canon(n,T):
    E=set(T); inc=[[t for t in T if t>>i&1] for i in range(n)]
    twin=[sum(1<<j for j in range(n) if all(t>>j&1 or (t^(1<<i)^(1<<j)) in E for t in inc[i])
              and all(t>>i&1 or (t^(1<<i)^(1<<j)) in E for t in inc[j])) for i in range(n)]
    def f(G):
        while True:
            H=[]
            for g in G:
                d={}
                for i in bits(g):
                    k=tuple(sorted(tuple((t&a).bit_count() for a in G) for t in inc[i]))
                    d[k]=d.get(k,0)|(1<<i)
                H.extend(d[k] for k in sorted(d))
            if len(H)==len(G): break
            G=H
        cand=[(g.bit_count(),k) for k,g in enumerate(G) if g.bit_count()>1]
        if not cand:
            v=[g.bit_length()-1 for g in G]
            return tuple(sorted(sum(((t>>i)&1)<<j for j,i in enumerate(v)) for t in T))
        _,k=min(cand)
        u=G[k]; ans=None
        while u:
            a=u&-u; u&=~twin[a.bit_length()-1]
            z=f(G[:k]+[a,G[k]^a]+G[k+1:])
            if ans is None or z<ans: ans=z
        return ans
    return f([(1<<n)-1])

@lru_cache(None)
def spaces(n):
    if n==2: return ((),)
    Z=set()
    for T in spaces(n-1):
        F=flats(n-1,T)
        for g,u in match(F):
            H={F[i] for i in bits(g)}
            Z.add(canon(n,tuple(set(T)-H)+tuple(t|(1<<(n-1)) for t in H)))
    return sorted(Z)

# Six red points and h collinear: send that line to infinity in the
# dual. For 8 or 9 blues, the two finite reds each have precisely ONE
# exceptional blue secant: the other six rays use six distinct blues,
# leaving at most three blues, and a finite red is itself unsafe.
# The exceptional secants have disjoint blue labels (a common blue
# would not witness any red pair). All remaining blue secants must
# split into seven parallel classes. Screen ALL subsets of blues and
# ALL subsets of ideal marks, keeping pencil subsets exempt.
def sweep(n,T):
    F=flats(n,T); N=len(F); full=(1<<N)-1
    S=np.arange(1,1<<n); sz=np.array([int(s).bit_count() for s in S],dtype=np.int16)
    M=sz*(sz-1)//2
    pen=sz<=2
    costs=[]
    for f in F:
        z=np.array([(int(s)&f).bit_count() for s in S],dtype=np.int16)
        M-=np.where(z>=3,z*(z-1)//2+z-3,0)
        pen|=z==sz
        costs.append(np.where(z>=2,z+1,0))
    if np.any((M<3)&~pen): return Counter(),[]
    K=sum(costs)
    # One ideal point plus S is a pencil if S is contained in one
    # marked flat, or |S|=1. For a finite pencil not marked it is a
    # near-pencil, which meets Melchior automatically.
    groups=[]
    for g,u in match(F):
        w=sum((costs[i] for i in bits(g)),np.zeros_like(M))
        if np.any((M+sz-w<3)&~pen): continue
        groups.append((g,u,w))
    H=Counter(); examples=[]
    for i,j in combinations(range(N),2):
        a,b=F[i],F[j]
        if a&b or max(a.bit_count(),b.bit_count())>n-6: continue
        D=K-costs[i]-costs[j]
        # M(S + 7 ideal marks) = M(S)+7|S| -4 -D.
        if np.any(M+7*sz-4-D<3): continue
        H['exception pairs']+=1
        rem=full^(1<<i)^(1<<j)
        # With one mark removed the other six contribute -3 at infinity.
        allowed=[(g,u,w) for g,u,w in groups if g&rem==g and not np.any(M+6*sz-3-D+w<3)]
        at=[[] for _ in F]
        for k,(g,u,w) in enumerate(allowed):
            for v in bits(g): at[v].append(k)
        occurrences=sorted(bits(rem),key=lambda v:len(at[v]))
        def cover(left,chosen):
            if not left:
                # The six red directions must all witness blue pairs.
                if len(chosen)<6: return
                if len(chosen)==6:
                    empty=next((k for k,(g,u,w) in enumerate(allowed) if not g),None)
                    if empty is None: return
                    chosen=chosen+[empty]
                H['seven classes']+=1
                W=np.sort(np.array([allowed[k][2] for k in chosen]),axis=0)[::-1].cumsum(axis=0)
                if any(np.any(M+d*sz+(3-d)-W[d-1]<3) for d in range(2,6)): return
                H['all subfamilies']+=1
                U=[allowed[k][1] for k in chosen]
                # In each of six red directions both centers need a
                # solitary blue. Their six choices at either center
                # are distinct and avoid its own exceptional secant.
                for h in range(7):
                    red=[k for k in range(7) if k!=h]
                    if any(not allowed[chosen[k]][0] for k in red): continue
                    def assignments(exc):
                        opts=[((1<<n)-1)&~(U[k]|exc) for k in red]
                        if 0 in opts: return []
                        seq=sorted(range(6),key=lambda k:opts[k].bit_count())
                        out=[]; v=[None]*6
                        def go(l,used):
                            if l==6:
                                out.append((tuple(v),used)); return
                            k=seq[l]
                            for x in bits(opts[k]&~used):
                                v[k]=x; go(l+1,used|(1<<x))
                        go(0,0)
                        return out
                    A=assignments(a)
                    if not A: continue
                    B=assignments(b)
                    valid=False
                    for p,v in A:
                        for q,w in B:
                            same=sum(x==y for x,y in zip(p,q))
                            missing=((1<<n)-1)^(v|w)
                            if same>1 or missing.bit_count()>1 or (same and missing) or missing&(a|b): continue
                            valid=True; break
                        if valid: break
                    if valid:
                        H['marked diagrams admitting rays']+=1
                        if len(examples)<1:
                            examples.append((T,(a,b),[[F[z] for z in bits(allowed[k][0])] for k in chosen],h,p,q))
                return
            if len(chosen)==7: return
            f=next(v for v in occurrences if left>>v&1)
            for k in at[f]:
                g=allowed[k][0]
                if g&left==g: cover(left^g,chosen+[k])
        cover(rem,[])
    return H,examples

start=monotonic()
for n,ws in [(8,{17,18,19,20,21}),(9,{20,23,24,25,26})]:
    total=Counter(); live=[]; ex=[]
    for T in spaces(n):
        F=flats(n,T); W=sum(t.bit_count()-1 for t in F)
        if W not in ws or not T or max(t.bit_count() for t in T)>6: continue
        hist,sample=sweep(n,T)
        total.update(hist)
        if sample:
            live.append((T,hist['marked diagrams admitting rays']))
            if not ex: ex=sample
    print("b",n,"six reds+h at infinity, labeled relative to fixed blue skeleton",
          dict(total),"live blue skeletons and marked-diagram counts",live,
          "first partial diagram",ex,"elapsed",round(monotonic()-start,1),flush=True)
```
