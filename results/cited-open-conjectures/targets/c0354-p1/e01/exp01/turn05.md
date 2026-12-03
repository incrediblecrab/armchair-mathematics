```python
from itertools import product
from functools import cache
from collections import Counter
from math import comb
from time import monotonic
import sympy as sp
import numpy as np
import networkx as nx

# All-parameter Hall certificate for the specified nested splice, d=1.
cells = list(product((-1,0,1),(0,1),(0,1),(0,1),(-1,0,1)))
def flags(c):
    x,a,j,b,y = c
    return x >= 0 and y+j+b <= 1, x+a+j >= 1 and y <= 0

D = [c for c in cells if flags(c)==(False,True)]
R = [c for c in cells if flags(c)==(True,False)]
def bad(c,e):
    x,a,j,b,y = c
    X,A,J,B,Y = e
    return (x+X+a*A+j*J+b*B < 0 or
            -y-Y+(1-a)*(1-A)+(1-j)*(1-J)+(1-b)*(1-B) < 0)

keys = sorted(set((c[0],c[-1]) for c in D+R))
rows = set()
for mask in range(1<<len(D)):
    ds = [c for i,c in enumerate(D) if mask>>i & 1]
    rs = [e for e in R if any(bad(c,e) for c in ds)]
    counts = Counter((c[0],c[-1]) for c in rs)
    counts.subtract((c[0],c[-1]) for c in ds)
    rows.add(tuple(counts[key] for key in keys))

# Normalized X weights (1+u,1,z); Y weights (w,1,1+v).
# u=(p-1)/(r+1); z=L(p+2r,r-1)/C(p+2r,r); similarly v,w.
# z<=r/(p+1) by a geometric series, so uz<=1, vw<=1.
# (|Q|-|P|)/(2 C_X C_Y)=u(w+1)-v(z+1).
# By reflection/complementation take |P|>=|Q|. Reducing v to
# u(w+1)/(z+1) can only decrease each Hall slack (only R has y=1).
# At a tie, each slack is affine in u. It suffices to check 0 and
# min(1/z,(z+1)/(w(w+1))). Clear denominators before expanding.
s,k = sp.symbols("s k")
def certificate(label,z,w,den,na,nb):
    # na=den*(1+u), nb=den*(1+v); no exclusive profile uses both.
    basis = []
    for x,y in keys:
        if x==-1:
            assert y!=1
            f = na*(w if y==-1 else 1)
        elif y==1:
            f = nb*(z if x==1 else 1)
        else:
            f = den*(z if x==1 else 1)*(w if y==-1 else 1)
        basis.append(sp.Poly(f,s,k).as_dict())
    mons = sorted(set().union(*(b.keys() for b in basis)))
    coeffs = [[int(b.get(m,0)) for b in basis] for m in mons]
    badrows = []
    allcoef = []
    for row in rows:
        vec = [sum(a*b for a,b in zip(row,col)) for col in coeffs]
        allcoef.extend(vec)
        if min(vec)<0: badrows.append(row)
    print("Hall certificate",label,"rows",len(rows),"monomials",len(mons),
          "coefficient range",(min(allcoef),max(allcoef)),
          "negative rows",len(badrows),"sample",badrows[:1],flush=True)

certificate("u=v=0",s,k,1,1,1)
z,w = s+k,s
den = z*(z+1)
certificate("z>=w, uz=1",z,w,den,(z+1)**2,den+w+1)
z,w = s,s+k
den = w*(w+1)
certificate("w>=z, vw=1",z,w,den,den+z+1,(w+1)**2)
certificate("z=w=0, u=v arbitrary",0,0,1,1+s,1+s)

# Uniform-layer enclosing product Q against a maximizing Katona product P.
# Include nonnested placements. The five blocks are:
# P-left/Q-left, P-left/Q-right, P-free, P-right/Q-left, P-right/Q-right.
@cache
def L(m,i):
    return sum(comb(m,j) for j in range(min(m,i)+1))

@cache
def bench(p,q,h,e):
    scores = [(1<<e)*L(p+2*i,i)*L(q+2*(h-i),h-i) for i in range(h+1)]
    b = max(scores)
    return b,tuple(i for i,v in enumerate(scores) if v==b)

def singleton_range(lo,hi):
    return [(v,v) for v in range(lo,hi+1)]

def solve(p,q,h,e,i,delta,j,a,g,b):
    n = p+q+2*h+e
    layer = p+h+delta
    t = max(p,2*layer-n+q)
    cap = layer-t-j
    m,ell = p+2*i,q+2*(h-i)
    X,Y = m-a,ell-b
    assert X+g+b==t+2*j
    sizes = [X,a,e,b,Y]
    pthr,qthr,pcap = p+i,t+j,h-i
    xmin = max(0,min(pthr-a,qthr-g-b))
    ymax = min(Y,max(pcap,cap))
    # Past xpool, membership no longer depends on x, X guarantees p
    # common ones with every eligible partner, and supplies no common zeros.
    # Below ypool the dual facts hold. Thus pooling loses no fine-profile cuts.
    xpool = max(pthr,qthr,X+p-xmin,xmin)
    ypool = min(pcap-b,cap-a-(e-g),Y-q-ymax,ymax)
    xs = singleton_range(xmin,min(X,xpool-1))
    if xpool<=X: xs.append((xpool,X))
    ys = ([(0,ypool)] if ypool>=0 else [])+singleton_range(max(0,ypool+1),ymax)
    bins = [xs,singleton_range(0,a),singleton_range(0,e),singleton_range(0,b),ys]
    Gs = [[(lo,hi,L(M,hi)-L(M,lo-1)) for lo,hi in intervals]
          for M,intervals in zip(sizes,bins)]
    D,R,K = [],[],[]
    for v in product(*Gs):
        (xl,xh,_),(aa,_,_),(ff,_,_),(bb,_,_),(yl,yh,_) = v
        ps = (xl+aa>=pthr and bb+yh<=pcap)
        qs = (xl+g*ff+bb>=qthr and aa+(e-g)*ff+yh<=cap)
        assert ps==(xh+aa>=pthr and bb+yl<=pcap)
        assert qs==(xh+g*ff+bb>=qthr and aa+(e-g)*ff+yl<=cap)
        if not (ps or qs): continue
        weight = v[0][2]*v[1][2]*v[2][2]*v[3][2]*v[4][2]
        (K if ps and qs else R if ps else D).append(
            (tuple(c[0] for c in v),tuple(c[1] for c in v),weight))
    common = sum(v[2] for v in K)
    P = common+sum(v[2] for v in R)
    Q = common+sum(v[2] for v in D)
    B,splits = bench(p,q,h,e)
    assert P==B and Q==L(t+2*j,j)*L(n-t-2*j,cap)
    if not D or not R: return 0,None
    M = np.array(sizes,dtype=np.int16)
    def ar(V,h): return np.array([v[h] for v in V],dtype=np.int16)
    # Accumulate blockwise to avoid a 3D pair-by-block temporary.
    Il,Ol = np.zeros((len(D),len(R)),dtype=np.int16),np.zeros((len(D),len(R)),dtype=np.int16)
    dl,dh,rl,rh = ar(D,0),ar(D,1),ar(R,0),ar(R,1)
    for c in range(5):
        Il += np.maximum(0,dl[:,c,None]+rl[:,c]-M[c])
        Ol += np.maximum(0,M[c]-dh[:,c,None]-rh[:,c])
    edges = (Il<p)|(Ol<q)
    def twins(A,V):
        _,first,inv = np.unique(np.packbits(A,axis=1),axis=0,
                                  return_index=True,return_inverse=True)
        inv = inv.reshape(-1)
        weights = [0]*len(first)
        for group,v in zip(inv,V): weights[int(group)] += v[2]
        return first,inv,weights
    di,dm,dw = twins(edges,D)
    ri,rm,rw = twins(edges.T,R)
    graph = nx.DiGraph()
    source,sink = -1,-2
    nr,inf = len(dw),2**n+1
    for u,c in enumerate(dw): graph.add_edge(source,u,capacity=c)
    for v,c in enumerate(rw): graph.add_edge(nr+v,sink,capacity=c)
    for u,v in zip(*np.nonzero(edges[np.ix_(di,ri)])):
        graph.add_edge(int(u),nr+int(v),capacity=inf)
    cut,(left,right) = nx.minimum_cut(graph,source,sink)
    assert cut==sum(d["capacity"] for u,v,d in graph.edges(data=True)
                    if u in left and v in right)
    opt = P+Q-common-cut
    assert opt>=P
    if opt>P:
        ds = [d for l,d in enumerate(D) if int(dm[l]) in left]
        rs = [r for l,r in enumerate(R) if nr+int(rm[l]) in left]
        kept = ds+[r for l,r in enumerate(R) if nr+int(rm[l]) not in left]+K
        def minima(u,v):
            return (sum(max(0,l+k-m) for l,k,m in zip(u[0],v[0],sizes)),
                    sum(max(0,m-l-k) for l,k,m in zip(u[1],v[1],sizes)))
        vals = [minima(u,v) for l,u in enumerate(kept) for v in kept[l:]]
        I,O = min(z[0] for z in vals),min(z[1] for z in vals)
        assert I>=p and O>=q and opt==sum(v[2] for v in kept)
        return opt-P,dict(params=(p,q,n,i,layer,t,j,g),sizes=sizes,
                          donor=ds,removed=rs,P=P,Q=Q,B=B,opt=opt,
                          cut=cut,minima=(I,O))
    return 0,(P,Q,common,cut,len(D),len(R))

start = monotonic()
counts = Counter()
sample = None
witness = None
for p,q,h in [(2,162,100),(2,2,24),(3,7,18),(6,6,16),(2,32,28),
              (12,32,32),(2,5,14),(2,2,8)]:
    for e in (1,0):
        B,splits = bench(p,q,h,e)
        n = p+q+2*h+e
        for i in splits:
            m,y = p+2*i,q+2*(h-i)
            for delta in (0,1,-1,2,-2):
                k0 = p+h+delta
                t = max(p,2*k0-n+q)
                for j,a,g in product(range(max(0,i-3),i+4),range(min(5,m)+1),range(e+1)):
                    b = t+2*j-(m-a)-g
                    if not (0<=b<=y and a+b<=5 and 0<=k0-t-j<=n-t-2*j): continue
                    gain,info = solve(p,q,h,e,i,delta,j,a,g,b)
                    counts[(e,"containment" if info is None else "cut",gain>0)] += 1
                    if sample is None and info is not None and not gain and a*b:
                        sample = ((p,q,n,i,k0,t,j,a,g,b),info)
                    if gain: witness=info; break
                if witness: break
            if witness: break
        if witness: break
    if witness or monotonic()-start>210: break
print("uniform-enclosing donors: counts",dict(counts),"last triple",(p,q,h))
print("first nonnested sample (parameters; P,Q,common,cut,#D,#R)",sample)
print("counterexample",witness)
```
