```python
import itertools, math
from collections import Counter
from functools import lru_cache

def put(B,x):
    while x:
        p=x.bit_length()-1
        if p not in B:
            B[p]=x
            return True
        x^=B[p]
    return False

def rank(X):
    B={}
    for x in X: put(B,x)
    return len(B)

@lru_cache(None)
def maj(a):
    return [sum((1 if 2*y.bit_count()<a else -1)*(-1)**((u&y).bit_count()%2)
                for y in range(1<<a)) for u in range(1<<a)]

def family(a,b,p,q,neg):
    n=a+b
    N=1<<n
    selector=N//2
    A=[1<<i for i in range(a)]
    B=[1<<(a+i) for i in range(b-1)]
    B.insert(q-1,((1<<p)-1)^sum(B[:q-1]))
    def side(forms,second):
        d=len(forms)
        F={}
        for u,w in enumerate(maj(d)):
            if not w: continue
            x=N
            for i,s in enumerate(forms):
                if u>>i&1: x^=s
            w*=N>>(d+1)
            if second and neg and (u>>(q-1))&1: w=-w
            F[x]=w
            F[x^selector]=-w if second else w
        return F
    F,G=side(A,False),side(B,True)
    H={x:F.get(x,0)+G.get(x,0) for x in F.keys()|G.keys()}
    S={x for x,w in H.items() if w}
    assert sum(H[x]**2 for x in S)==N*N
    return n,N,set(F),set(G),S,H

@lru_cache(None)
def tails(h,l,par,need):
    v=[]
    for i in range(h+1):
        for j in range((par-i)%2,l+1,2):
            v += [4*i+j]*min(need,math.comb(h,i)*math.comb(l,j))
    return sorted(v,reverse=True)[:need]

@lru_cache(None)
def flatLB(bh,bl,ah,al,t,holes):
    # B contributes bh heavy, bl light axes, including shared axes.
    # Among the exclusive A axes there is a t-dimensional linear code K
    # mapping into the homogenized span of B. Each odd point of K + <B axes>
    # lies in the affine B support flat. At most 'holes' such points cancelled.
    need=holes+1
    best=10**9
    for pivH in range(max(0,t-al),min(t,ah)+1):
        pivL=t-pivH
        other=sorted([4]*(ah-pivH)+[1]*(al-pivL))
        groups=[]
        for i in range(pivH+1):
            for j in range(pivL+1):
                base=4*i+j
                multiplicity=math.comb(pivH,i)*math.comb(pivL,j)
                cases=[]
                for par in (0,1):
                    # Lift a pivot word of Hamming size i+j to K.
                    # A zero pivot word lifts to zero; an exclusive A singleton
                    # cannot belong to span(B), since each odd point of that
                    # span belongs to the B flat, contrary to exclusivity.
                    if i+j==0:
                        if par: continue
                        extra=0
                    else:
                        m=(par-i-j)%2
                        if i+j==1 and m==0: m=2
                        if m>len(other): continue
                        extra=sum(other[:m])
                    cases.append([base+extra+x for x in tails(bh,bl,1-par,need)])
                if not cases: break
                groups.append((multiplicity,cases))
            else: continue
            break
        else:
            def bad(D):
                return sum(m*min(sum(y>D for y in c) for c in cases)
                           for m,cases in groups)>holes
            l,r=0,4*(bh+ah)+bl+al
            while l<r:
                m=(l+r)//2
                if bad(m): l=m+1
                else: r=m
            best=min(best,l)
    return best

def chain(X,H,init):
    B=init.copy()
    return [abs(H[x]) for x in sorted(X,key=lambda x:-abs(H[x])) if put(B,x)]

def census(a,b,p,q,neg):
    n,N,X,Y,S,H=family(a,b,p,q,neg)
    dx,dy,dxy=rank(X),rank(Y),rank(X|Y)
    assert len(X)==2**(dx-1) and len(Y)==2**(dy-1)
    I=S&X&Y
    records=set()
    for pat in itertools.product(range(3),repeat=len(I)):
        Q=[x for x,w in zip(sorted(I),pat) if w]
        init={}
        if not all(put(init,x) for x in Q): continue
        hi,lo=pat.count(2),pat.count(1)
        g0=sum(abs(H[x])*w for x,w in zip(sorted(I),pat))
        U=chain((S&X)-I,H,init)
        V=chain((S&Y)-I,H,init)
        for k in range(len(U)+1):
            for j in range(min(len(V),n-k-len(Q))+1):
                if not k+j+len(Q): continue
                ta=max(0,k-(dxy-dy))
                tb=max(0,j-(dxy-dx))
                for h in range(k+1):
                    for z in range(j+1):
                        G=g0+sum(U[:k])+sum(V[:j])+sum(U[:h])+sum(V[:z])
                        D=(G*G-1)//(N*N)
                        if D < (4 if h+z+hi else 1): continue
                        if D<flatLB(h+hi,k-h+lo,z,j-z,tb,len(X-S)): continue
                        if D<flatLB(z+hi,j-z+lo,h,k-h,ta,len(Y-S)): continue
                        records.add((k,h,j,z,pat,G,D))
    return records

for a,b in [(3,5),(3,7),(5,5),(5,7)]:
    agg=Counter()
    examples=[]
    for p in range(1,a+1):
        for q in range(p if a==b else 1,b+1):
            for neg in (0,1):
                R=census(a,b,p,q,neg)
                agg['tables']+=1
                if not R: agg['all {1,2} excluded']+=1
                elif not any(h==z==0 and 2 not in pat for k,h,j,z,pat,G,D in R):
                    agg['unit excluded only']+=1
                else: agg['unit unresolved']+=1
                if R:
                    examples.append(((p,q,neg),len(R),sorted(R)[:2]))
    print((a,b),dict(agg),'first survivors',examples[:8])
```
