```python
from collections import Counter, defaultdict
from functools import lru_cache
import time

# Locate the pieces of the unbounded query that actually require a
# regular-to-regular cover. In particular, test whether such pieces stay
# in a bounded neighborhood of a vertex, rather than a whole polygon facet.
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
    a,b,c,d=H; t=a*d-b*c
    return d*t,-b*t,-c*t,a*t
F=[I]
for H in F:
    for G in (A,B):
        K=mm(H,G)
        if K not in F: F.append(K)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,K)] for K in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; c,d,j=gen[s]; c,d=mv(F[h],(c,d))
    return x+c,y+d,mt[h][j]
def chart(u):
    x,y,j=u; c,d=mv(F[j],(1,1))
    for p,P in enumerate(F):
        Q=inv(P); X,Y=mv(Q,(12*x+c,12*y+d))
        if min(X,Y)>0: break
    h=fi[mm(Q,F[j])]; C,D=mv(F[h],(1,1)); X,Y=mv(Q,(x,y))
    return p,h,X-int(C<0),Y-int(D<0)
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v

N=68
el=[(0,0,0)]; ids={el[0]:0}; L=[0]; par=[None]; words=['']
for i,u in enumerate(el):
    if L[i]==N: break
    for s in range(3):
        v=step(u,s)
        if v not in ids:
            ids[v]=len(el); el.append(v); L.append(L[i]+1)
            par.append((i,s)); words.append(words[i]+str(s))
ch=[chart(u) for u in el]
n=len(el)
down=[0]*n; cov=[0]*n; up=[0]*n; ideals=[1]+[0]*(n-1)
for v in range(1,n):
    t,s=par[v]
    for j in [t]+[ids[step(el[i],s)] for i in bits(down[t])]:
        down[v]|=1<<j; up[j]|=1<<v
        if L[j]+1==L[v]: cov[v]|=1<<j; ideals[v]|=ideals[j]
    ideals[v]|=1<<v
    assert down[v].bit_count()==L[v]

off=defaultdict(Counter); cor=defaultdict(Counter); top_kind=defaultdict(Counter)
maxima={}; totals=Counter(); minhit=Counter(); maxpos=Counter()
wallpar=Counter(); leading=defaultdict(set)
def record(tag,v,x):
    p,h,a,b=ch[v]; r,g,c,d=ch[x]
    k=L[v]-L[x]; C=2*(a-c)+(b-d); D=3*(a-c)+2*(b-d)
    cor[tag][k]+=1; off[tag][C,D]+=1
    top_kind[tag][min(a,2),min(b,2)]+=1
    key=(tag,k)
    if k>maxima.get(tag,(-1,))[0]:
        maxima[tag]=(k,ch[v],ch[x],words[v],words[x])
    leading[tag].add((p,h,r,g))
start=time.monotonic()
for v in range(n):
    J=ideals[v]; P=0; rank=L[v]
    for x in bits(J):
        q=(J&up[x]).bit_count()+L[x]-rank
        assert q>=0
        if q: P|=1<<x
    # Compute S using regular starts, not a union over the dense P.
    S=P; M=0
    for x in bits(J^P):
        ds=up[x]&P
        if ds:
            S|=1<<x; M|=1<<x; record("marked",v,x)
            m=L[(ds&-ds).bit_length()-1]-L[x]
            minhit[m]+=1
            if m>1: record("no positive cover",v,x)
    R=J^P; Z=J^S
    for y in bits(M):
        bad=cov[y]&Z
        if bad:
            x=(bad&-bad).bit_length()-1
            z=next(bits(P&up[y]))
            print("OBSTRUCTION words x,y,z,w:",[words[i] for i in (x,y,z,v)],flush=True)
            print("up-neighbors at x and their degrees:",[(words[j],L[j]+(up[j]&J).bit_count()) for j in bits(up[x]&J)])
            raise SystemExit
        if cov[y]&R: record("marked with regular lower cover",v,y)
        for x in bits(cov[y]&R):
            record("regular below marked",v,x)
    # Maximal positive vertices, obtained by clearing their strict ideals.
    U=P
    while U:
        x=U.bit_length()-1; U&=~ideals[x]
        maxpos[L[v]-L[x]]+=1
    if M:
        p,h,a,b=ch[v]; wallpar[a,b]+=1
    totals.update(tops=1,pairs=J.bit_count(),positive=P.bit_count(),marked=M.bit_count(),tops_marked=bool(M))
print("N, seconds, totals:",N,round(time.monotonic()-start,2),dict(totals))
for tag in cor:
    print(tag,"coranks",dict(sorted(cor[tag].items())),"capped top parameters",dict(sorted(top_kind[tag].items())),
          "distinct (p,h,r,g)",len(leading[tag]),"extremal example",maxima[tag])
    print("offset ranges C,D, min(C,D),max(C,D):",
          [(min(f(c,d) for c,d in off[tag]),max(f(c,d) for c,d in off[tag]))
           for f in (lambda c,d:c,lambda c,d:d,min,max)])
print("minimum detecting reflection gaps:",dict(minhit))
print("maximal positive coranks:",dict(sorted(maxpos.items())))
print("top parameter pairs admitting a marked start:",dict(sorted(wallpar.items())))
```
