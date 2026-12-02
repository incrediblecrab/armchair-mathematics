```python
from collections import Counter
from itertools import combinations
import numpy as np
import sympy as s
from sympy.combinatorics import Permutation, PermutationGroup

I = bytes(range(24))
ALL = (1 << 24) - 1
def inv(g): return bytes(sorted(I, key=g.__getitem__))
def tab(g): return bytes.maketrans(I,g)
def pg(gs): return PermutationGroup([Permutation(list(g),size=24) for g in gs or [I]])
def raw(g): return bytes(g(i) for i in I)
mg = [bytes.fromhex(t) for t in (
    '0102030405060708090a0b0c0d0e0f101112131415160017',
    '17160b0f1109130d14051002150712030a040e06080c0100',
    '0010030802130d0e0904050a010c1115060f12140b071617')]
M = pg(mg)
assert M.order() == 244823040

def mask(C): return sum(1<<int(i) for i in C)
poly = mask((0,1,5,6,7,9,11))
C = [0]
for j in range(12): C += [w^(poly<<j) for w in C]
C = [w|((w.bit_count()%2)<<23) for w in C]
O = sorted(w for w in C if w.bit_count()==8)
W = sorted(w for w in C if w.bit_count()==12)
W0 = W[0]
side = [i for i in I if W0>>i&1]
other = [i for i in I if not (W0>>i&1)]
def setaction(g):
    T=np.zeros((3,256),dtype=np.int32).tolist()
    for b in range(3):
        t=T[b]
        for j in range(1,256):
            v=j&-j
            t[j]=t[j-v] | 1<<g[8*b+v.bit_length()-1]
    a,b,c=T
    return lambda z:tuple(sorted(a[x&255]|b[(x>>8)&255]|c[x>>16] for x in z))

def orbit(base,gs,action):
    fs=list(map(action,gs)); ts=list(map(tab,gs))
    states=[base]; index={base:0}; trans=[I]; edges=[]
    for i,z in enumerate(states):
        row=[]
        for f,t in zip(fs,ts):
            w=f(z); j=index.get(w)
            if j is None:
                j=len(states); index[w]=j; states.append(w)
                trans.append(trans[i].translate(t))
            row.append(j)
        edges.append(row)
    return states,index,trans,edges

def stab(gs,order,data,action):
    states,index,trans,edges=data
    want,rem=divmod(order,len(states)); assert rem==0
    H=pg([]); hs=[]; ts=list(map(tab,gs))
    for i,row in enumerate(edges):
        if H.order()==want: break
        for t,j in zip(ts,row):
            h=trans[i].translate(t).translate(tab(inv(trans[j])))
            if h!=I and not H.contains(Permutation(list(h),size=24)):
                assert action(h)(states[0])==states[0]
                hs.append(h); H=pg(hs)
                if H.order()==want: break
    assert H.order()==want
    return hs

def certificate(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C; x=s.Symbol("x")
    a=[k-c[i]-b[i] for i in range(d+1)]
    def Q(v): return s.Poly(v,x,domain=s.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1): f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    R=sorted((l,r,h) for h,e in g.factor_list()[1] for (l,r),m in
             h.intervals(eps=s.Rational(1,10**9)))
    assert len(R)==d+1 and R[-1][:2]==(k,k) and all(R[j][1]<R[j+1][0] for j in range(d))
    l,r,h=R[-2]; u=[Q(1),Q(x/k)]
    for j in range(1,d):
        u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j]))).rem(h))
    def D(i,j):return (i*i*(1-u[j])-j*j*(1-u[i])).rem(h)
    def sign(q):
        if q.is_zero:return 0
        L,R=l,r
        while True:
            lo=hi=0
            for v in q.all_coeffs():
                pr=(lo*L,lo*R,hi*L,hi*R)
                lo,hi=min(pr)+v,max(pr)+v
            if lo>0:return 1
            if hi<0:return -1
            L,R=h.refine_root(L,R,eps=(R-L)/4)
    return (str(h.as_expr()),str((l,r)),
            [(i,str(D(i,d-1).as_expr()),sign(D(i,d-1)),
              str(D(i,d).as_expr()),sign(D(i,d))) for i in range(d//2+1,d-1)])

outside=Counter()
def screen(name,data,gs,order,action,classbound,hs=None):
    states,index,trans,edges=data; n=len(states)
    if n<6:return
    if hs is None: hs=stab(gs,order,data,action)
    assert n*pg(hs).order()==order
    fs=list(map(action,hs))
    lab=[-1]*n; reps=[]; sizes=[]
    for i in range(n):
        if lab[i]>=0: continue
        r=len(reps); lab[i]=r; reps.append(i); q=[i]
        for j in q:
            for f in fs:
                z=index[f(states[j])]
                if lab[z]<0: lab[z]=r; q.append(z)
        sizes.append(len(q))
    r=len(reps)
    if r<6 or r>classbound:
        outside["rank<6" if r<6 else "rank exceeds irreducible count bound"]+=1
        if name.startswith("M24/"):print(name,"degree",n,"rank",r,flush=True)
        return
    lab=np.array(lab,dtype=np.int64)
    T=np.zeros((r,r,r),np.int64); star=[]
    for j,y in enumerate(reps):
        F=action(inv(trans[y]))
        v=np.fromiter((lab[index[F(w)]] for w in states),np.int64,count=n)
        star.append(int(v[0]))
        T[:,j,:]=np.bincount(v*r+lab,minlength=r*r).reshape(r,r)
    assert all(star[star[i]]==i for i in range(r))
    assert np.array_equal(T[0],np.eye(r,dtype=np.int64))
    assert np.all(T.sum(axis=2)==np.array(sizes)[:,None])
    if not all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2)):
        outside["noncommutative"]+=1
        if name.startswith("M24/"):print(name,"degree",n,"rank",r,"noncommutative",flush=True)
        return
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    moves=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]; rejects=[]
    def visit(A,start,chosen):
        dist=[-1]*r;dist[0]=0;q=[0]
        for j in q:
            for z in np.flatnonzero(A[j]):
                if dist[z]<0:dist[z]=dist[j]+1;q.append(int(z))
        d=max(dist)
        if len(q)==r and d<=4:
            counts["d<=4"]+=1<<(len(blocks)-start);return
        if len(q)<r:counts["disconnected"]+=1
        else:
            counts["d="+str(d)]+=1
            B=[];C=[]
            for j in range(d+1):
                lay=np.flatnonzero(np.array(dist)==j)
                vals=A[lay]@np.array([[int(v==k) for k in (j-1,j,j+1)] for v in dist],np.int64)
                bad=np.flatnonzero(np.any(vals!=vals[0],axis=1))
                if len(bad):
                    m=int(bad[0])
                    rejects.append(dict(blocks=chosen,valency=int(A[0].sum()),diameter=d,
                                shell=j, shell_sizes=[sum(sizes[t] for t in range(r) if dist[t]==v)
                                                      for v in range(d+1)],
                                witnesses=[(states[reps[lay[z]]],vals[z].tolist()) for z in (0,m)],
                                neighbor_reps=[states[reps[i]] for h in chosen for i in blocks[h]]))
                    break
                if j:C.append(int(vals[0,0]))
                if j<d:B.append(int(vals[0,2]))
            else:found.append((chosen,B,C,certificate(B,C)))
        for j in range(start,len(blocks)):visit(A+moves[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("EXHAUSTED",name,"degree",n,"|H|",order//n,"rank",r,"subdegrees",sizes,
          "counts including empty",dict(counts),"DR survivors",found,
          "rejection certificates",rejects[:6],flush=True)

# Exact negative witnesses for the two known large-diameter M22:2 survivors.
G22=M.stabilizer(23).stabilizer(22)
sw=mg[0].translate(tab(mg[1])).translate(tab(inv(mg[0])))
gs=[raw(g) for g in G22.generators]+[sw]
def reduce(gs):
    out=[]; G=pg([])
    for g in gs:
        if not G.contains(Permutation(list(g),size=24)):
            out.append(g); G=pg(out)
    return out
gs=reduce(gs)
assert pg(gs).order()==887040
screen("M22:2/dodecad root mask 4206333",orbit((4206333,),gs,setaction),gs,887040,setaction,24)

# Degree 40320 primitive coset action, without a coset-table database:
# canonicalize tH by applying H to the values of t^{-1}. H has two
# regular orbits on triples of distinct points of P^1(F23).
H=pg(mg[:2])
assert H.order()==6072
he=[raw(h) for h in H.generate_schreier_sims()]
norm={}
for c in range(2,24):
    if bytes((0,1,c)) in norm:continue
    for h in he:
        k=bytes((h[0],h[1],h[c]))
        assert k not in norm
        norm[k]=tab(inv(h))
assert len(norm)==24*23*22
def cosaction(g):
    gi=inv(g)
    def f(z):
        y=gi.translate(tab(z))
        return y.translate(norm[y[:3]])
    return f
base=cosaction(I)(I)
data=orbit(base,mg,cosaction)
assert len(data[0])==40320
screen("M24/PSL2(23)",data,mg,244823040,cosaction,26,mg[:2])
del data

# M12 and its outer extension are the stabilizers of a dodecad and of
# its unordered complementary pair, respectively. Test their suborbits
# on the named Golay objects, as well as an M11 point stabilizer.
m12=stab(mg,244823040,orbit((W0,),mg,setaction),setaction)
m12a=stab(mg,244823040,orbit(tuple(sorted((W0,ALL^W0))),mg,setaction),setaction)
m11=reduce([raw(g) for g in pg(m12).stabilizer(side[0]).generators])
assert [pg(g).order() for g in (m12,m12a,m11)]==[95040,190080,7920]
sextets=sorted({tuple(sorted([t]+[t^w for w in O if t&w==t]))
                for cc in combinations(range(24),4) for t in [mask(cc)]})
trios=sorted({tuple(sorted((u,v,ALL^u^v))) for j,u in enumerate(O)
              for v in O[j+1:] if u&v==0})
for name,gs,order,bound in (("M12",m12,95040,15),("M12:2",m12a,190080,30),
                            ("M11",m11,7920,10)):
    things=[("octad",[(w,) for w in O]),("dodecad",[(w,) for w in W]),
            ("dodecad-pair",[(w,ALL^w) for w in W if w<ALL^w]),
            ("sextet",sextets),("trio",trios),
            ("cross-pair",[(1<<i|1<<j,) for i in side for j in other])]
    for k in (2,3,4,5,6):
        things.append((str(k)+"-subset",[(mask(cc),) for part in (side,other) for cc in combinations(part,k)]))
    for label,objects in things:
        rem=set(objects)
        while rem:
            root=min(rem)
            data=orbit(root,gs,setaction)
            assert all(z in rem for z in data[0])
            rem.difference_update(data[0])
            screen(f"{name}/{label} base={root}",data,gs,order,setaction,bound)
print("Outside hypothesis (separate object presentations):",dict(outside),flush=True)
```
