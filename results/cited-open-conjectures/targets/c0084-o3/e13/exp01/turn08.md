```python
import itertools as it
from collections import Counter
import hashlib

# For the moving regression base, compute the defects at x and both old
# detectors as exact univariate functions, independently of gap compression.
E=(1,2,3); O=(0,0,0)
def act(g,p): return tuple(p[i-1] if i>0 else -p[-1-i] for i in g)
def inv(g): return tuple(g.index(i)+1 if i in g else -1-g.index(-i) for i in E)
def dot(a,b): return sum(i*j for i,j in zip(a,b))
def pos(r): return next(i for i in r if i)>0
def add(p,q): return tuple(i+j for i,j in zip(p,q))
G=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E)
         for s in it.product((-1,1),repeat=3))
R=[r for r in it.product((-1,0,1),repeat=3) if r!=O]
A=[r for r in R if pos(r) and dot(r,r)<=2]
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
old={E,*[f for _,f in S[1:]]}
factors=[h for h in G if h not in old]
def mirror(a):
    b=tuple(2*i//dot(a,a) for i in a)
    f=tuple(next((j+1)*v for j in range(3) if (v:=int(i==j)-b[i]*a[j])) for i in range(3))
    return b,f
mir=[mirror(a) for a in A]
neg={g:[int(not pos(act(inv(g),a))) for a in A] for g in G}
def length(p,g): return sum(abs(dot(a,p)-e) for a,e in zip(A,neg[g]))
def left(s,x):
    b,f=S[s]; p,g=x
    return add(b,act(f,p)),act(f,g)
def word(x):
    out=[]
    while (l:=length(*x)):
        for s in range(4):
            y=left(s,x)
            if length(*y)==l-1:
                out.append(s); x=y; break
        else: raise AssertionError
    return out
def bounds(h):
    wd=word(((0,-6,0),h))
    live={(O,E)}
    for s in reversed(wd):
        live.update([left(s,x) for x in live])
    by={g:[] for g in G}
    for p,g in live: by[g].append(p)
    return {g:[max(dot(r,p) for p in by[g])-6 for r in R] for g in G},len(wd)-30

# Store (slope, constant) for each affine function on the final ray.
def ev(l,n): return l[0]*n+l[1]
def ceil(a,b): return -((-a)//b)
def min_tail(lines):
    best=min(lines)
    return best,max([3]+[ceil(best[1]-c,a-best[0]) for a,c in lines if a>best[0]])
def feasible_tail(lines):
    assert all(a>=0 for a,c in lines)
    if any(a==0 and c<0 for a,c in lines): return False,3
    return True,max([3]+[ceil(-c,a) for a,c in lines if a])
def defect(H,L,P,Q,g):
    def lines(h): return [(2-dot(r,P),c-dot(r,Q)) for r,c in zip(R,H[h])]
    live=lines(g); present,N=feasible_tail(live)
    pieces=[]
    for b,f in mir:
        half=[[],[]]; orth=[]
        for r,(a,c) in zip(R,lines(act(f,g))):
            m=dot(r,b)
            if m:
                assert a%abs(m)==0
                half[m<0].append((a//abs(m),c//abs(m)))
            else: orth.append((a,c))
        ok,threshold=feasible_tail(orth)
        lo,nl=min_tail(half[1]); hi,nh=min_tail(half[0])
        ww=(lo[0]+hi[0],lo[1]+hi[1]+1)
        assert ww[0]>=0
        if not ok: tail=(0,0)
        elif ww[0]:
            tail=ww; threshold=max(threshold,nl,nh,ceil(-ww[1],ww[0]))
        else:
            tail=(0,max(0,ww[1])); threshold=max(threshold,nl,nh)
        pieces.append((orth,half,tail))
        N=max(N,threshold)
    def exact(n):
        if not all(ev(l,n)>=0 for l in live): return None
        degree=sum(max(0,1+sum(min(ev(l,n) for l in side) for side in halves))
                   for orth,halves,_ in pieces if all(ev(l,n)>=0 for l in orth))
        return degree-10*n-L
    tail=(sum(t[0] for _,_,t in pieces)-10,sum(t[1] for _,_,t in pieces)-L) if present else None
    assert exact(N)==(None if tail is None else ev(tail,N))
    assert exact(N+1)==(None if tail is None else ev(tail,N+1))
    seq=[exact(n) for n in range(3,N)]
    while seq and seq[-1]==(None if tail is None else ev(tail,N-1)):
        seq.pop(); N-=1
    return tuple(seq),tail

# k=M=4-2n and k=1 in the e1-e2 mirror family.
rays=[((-2,0,0),(3,-1,-2),(1,-3,2)),
      ((-2,0,0),(3,-1,-2),(-3,1,2)),
      ((0,-2,0),(0,2,-2),(-3,1,2))]
summary=Counter(); zero=[]; digest=hashlib.sha256(); trans=Counter()
for h in factors:
    H,L=bounds(h)
    vals=[defect(H,L,*ray) for ray in rays]
    digest.update(repr((h,L,vals)).encode("ascii"))
    for seq,tail in vals: trans[len(seq),None if tail is None else tail[0]]+=1
    seq,t=vals[0]
    summary[seq,t]+=1
    if t==(0,0):
        zero.append((h,L,vals))
print("moving-base defect laws (finite prefix from n=3, final affine law) / multiplicity:")
for k,v in sorted(summary.items(),key=str): print(k,v)
print("zero-base finite factors: (h, ell(w)-10n, laws for base, k=M, k=1)")
for z in zero: print(z)
print("all 132 rays by (prefix length, final defect slope):",sorted(trans.items(),key=str))
print("exact-ray digest:",digest.hexdigest())
```
