```python
from itertools import combinations_with_replacement, combinations
from collections import Counter
from time import monotonic

def blue(a,b):
    return (a-b)%8 in (0,1,2,6,7)

def cap(n,q):
    return sum(n-h for h in range(1,min(n,q)))

def profiles(q):
    if q==16:
        return [((1,)*8,(5,)*8)]
    B=5*q//2
    out=[]
    for h in combinations_with_replacement(range(8),q//2):
        s=tuple(h.count(i) for i in range(8))
        if max(s)==len(h) or s!=min(tuple(s[(a+d*i)%8] for i in range(8))
                                    for a in range(8) for d in (-1,1)):
            continue
        x=tuple(3*q-B-s[i]-s[(i+3)%8]-s[(i+6)%8] for i in range(8))
        w=[a for a in range(8) for _ in range(x[a])]
        if sum(blue(a,b) for a,b in combinations(w,2))<=cap(B,q):
            out.append((s,x))
    return sorted(out,key=lambda z:(sum(a*a for a in z[0]),
        max(abs(8*sum(z[0][(i+j)%8] for j in range(k))-k*sum(z[0]))
            for i in range(8) for k in range(1,8)),z[0]))

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def score(w):
    n=len(w)
    L=[[1]*n for _ in w]; R=[[1]*n for _ in w]
    for i in reversed(range(n)):
        for j in range(i+1,n):
            L[i][j]=L[i][j-1]; R[i][j]=R[i+1][j]
            if blue(w[i],w[j]):
                L[i][j]=max(L[i][j],1+R[i+1][j])
                R[i][j]=max(R[i][j],1+L[i][j-1])
    return max(row[-1] for row in L)

class Timeout(Exception): pass

def search(q,x,seconds):
    # A pass removes the first earlier neighbour of each vertex, if any.
    # Its first vertex becomes isolated. On the other vertices the residual
    # must avoid the opposite-start AP_q: the first edge of such a path
    # survived, so we can prepend its column's strictly earlier neighbour.
    # Conversely a left-start AP_(q+1) leaves its last q vertices as a
    # right-start path after this pass (each edge has an earlier row
    # witness along the path). For the search only necessity is needed.
    w=[a for a in range(8) for _ in range(x[a])]
    N=len(w); full=(1<<N)-1
    g=tuple(sum(1<<j for j in range(N) if i!=j and blue(w[i],w[j])) for i in range(N))
    D=cap(N,q)-sum(a.bit_count() for a in g)//2
    start=monotonic(); deadline=start+seconds
    calls=0; finish=Counter(); prunes=Counter()
    def transpose(pred):
        succ=[0]*N
        for v in range(N):
            for u in bits(pred[v]): succ[u]|=1<<v
        return tuple(succ)

    def visit(g,active,h,pred,U,root,credit):
        nonlocal calls
        calls+=1
        if calls%128==0 and monotonic()>deadline: raise Timeout
        if not U:
            finish[q-h+1]+=1
            rest=active^(1<<root)
            if h==2 or not any(g[v]&rest for v in bits(rest)):
                seq=sorted(range(N),key=lambda v:pred[v].bit_count(),
                           reverse=(q-h)%2==1)
                word=[w[v] for v in seq]
                val=score(word)
                assert val<=q,(q,x,word,val)
                assert not any(not (blue(a,b) or blue(a,c) or blue(b,c))
                               for a,b,c in combinations(word,3))
                return word,val
            return visit(g,rest,h-1,transpose(pred),rest,-1,credit)

        # U contains precisely the columns not yet assigned a parent
        # and not already passed as roots. A vertex outside E cannot
        # affect this pass; E only shrinks. The next pivot is first in E.
        E=U
        for v in bits(U): E|=g[v]
        E&=active
        candidates=[v for v in bits(E) if not pred[v]&E]
        twin_keys=set()
        for v in candidates:
            b=1<<v; missed=bool(U&b)
            newcredit=credit-int(missed and root!=-1)
            if newcredit<0: continue
            if root==-1 and h==q and len(set(x))==1 and w[v]!=0: continue
            targets=g[v]&U
            # Only interchangeable if adjacency, active/column status,
            # and both directions of the accumulated poset permit it.
            su=sum(1<<j for j in bits(active) if pred[j]&b)
            context=(missed,pred[v]&active,su)
            k1=(context,0,g[v]&active); k2=(context,1,(g[v]&active)|b)
            if k1 in twin_keys or k2 in twin_keys: continue
            twin_keys.update((k1,k2))
            r=v if root==-1 else root
            ng=list(g); ng[v]&=~targets
            for z in bits(targets): ng[z]&=~b
            rest=active^(1<<r)
            # Residual deficit is at most newcredit: future unparented
            # columns only decrease it. Deleting any residual vertex
            # must leave an AP_h-free graph, so its final degree must
            # be at least h-2-newcredit. Degrees cannot increase.
            need=h-2-newcredit
            if any((ng[z]&rest).bit_count()<need for z in bits(rest)):
                prunes["degree"]+=1
                continue
            # Stronger: delete a set of small-degree vertices. Each
            # deletion of degree d<h-2 uses h-2-d units of deficit.
            if newcredit>0:
                alive=rest; slack=newcredit
                while alive.bit_count()>=h:
                    low=next((z for z in bits(alive) if (ng[z]&alive).bit_count()<h-2),-1)
                    if low<0: break
                    slack-=(h-2)-(ng[low]&alive).bit_count()
                    if slack<0: break
                    alive^=1<<low
                if slack<0:
                    prunes["subset"]+=1
                    continue
            other=E^b
            anc=pred[v]|b
            # Close all new comparisons v<other transitively, even
            # through vertices removed in a preceding pass.
            np=tuple(P|anc if (other>>j&1 or P&other) else P
                     for j,P in enumerate(pred))
            ans=visit(tuple(ng),active,h,np,U&~(b|targets),r,newcredit)
            if ans is not None: return ans
        return None

    try:
        hit=visit(g,full,q,(0,)*N,full,-1,D)
        status="HIT" if hit else "EXCLUDED"
    except Timeout:
        status="TIMEOUT"; hit=None
    return status,D,calls,dict(sorted(finish.items())),dict(prunes),hit,round(monotonic()-start,3)

jobs=[(6,0,4),(16,0,40)]
jobs += [(8,i,5) for i in range(4)]
jobs += [(10,i,5) for i in range(len(profiles(10)))]
jobs += [(12,i,6) for i in range(12)]
for q,i,budget in jobs:
    s,x=profiles(q)[i]
    r=search(q,x,budget)
    print(q,i,"s="+''.join(map(str,s)),"x="+''.join(map(str,x)),*r,flush=True)
    if r[0]=="HIT": break
```
