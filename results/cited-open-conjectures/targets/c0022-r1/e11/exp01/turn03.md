```python
from collections import Counter
from itertools import combinations
from shutil import which
import numpy as np
import sympy as s
from sympy.combinatorics import Permutation, PermutationGroup

print("Local algebra tools:", {t: which(t) for t in ("gap", "sage")}, flush=True)
I = bytes(range(24))
ALL = (1 << 24) - 1
def inv(g):
    return bytes(sorted(I, key=g.__getitem__))
def tab(g):
    return bytes.maketrans(I,g)
def P(g):
    return Permutation(list(g),size=24)
def raw(p):
    return bytes(p(i) for i in I)
def group(gs):
    return PermutationGroup([P(g) for g in gs or [I]])
def reduced(gs):
    out=[]; H=group([])
    for g in gs:
        if not H.contains(P(g)):
            out.append(g); H=group(out)
    return out
def action(g):
    T=[]
    for off in (0,8,16):
        t=[0]*256
        for i in range(1,256):
            v=i&-i
            t[i]=t[i-v] | 1<<g[off+v.bit_length()-1]
        T.append(t)
    a,b,c=T
    def f(z):
        return tuple(sorted(a[w&255]|b[(w>>8)&255]|c[w>>16] for w in z))
    return f

poly=sum(1<<j for j in (0,1,5,6,7,9,11))
code=[0]
for j in range(12):
    code += [w^(poly<<j) for w in code]
code=[w|((w.bit_count()%2)<<23) for w in code]
O=sorted(w for w in code if w.bit_count()==8)
W=sorted(w for w in code if w.bit_count()==12)
assert (len(O),len(W))==(759,2576)
oset=set(O)
def preserves(g):
    f=action(g)
    return all(f((w,))[0] in oset for w in O)

a=bytes([(i+1)%23 for i in range(23)]+[23])
c=bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0])
b=list(I)
for cyc in ((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)):
    for i,j in zip(cyc,cyc[1:]+cyc[:1]): b[i-1]=j-1
b=bytes(b)
neg=bytes([(-i)%23 for i in range(23)]+[23])
mg=[a,c]+[g for g in (b,neg.translate(tab(b)).translate(tab(neg))) if preserves(g)]
assert preserves(a) and preserves(c)
M=group(mg)
if M.order()!=244823040:
    mem=[[j for j,w in enumerate(O) if w>>i&1] for i in I]
    pat=[0]*759; profiles=[]
    for i in I:
        profiles.append(sorted(pat[j] for j in mem[i]))
        for j in mem[i]: pat[j]|=1<<i
    def lifts(xs,used,pat):
        i=len(xs)
        if i==24:
            yield bytes(xs)
            return
        for q in ([i] if i<5 else I):
            if used>>q&1 or sorted(pat[j] for j in mem[q])!=profiles[i]: continue
            pp=pat.copy()
            for j in mem[q]: pp[j]|=1<<i
            yield from lifts(xs+[q],used|1<<q,pp)
    for g in lifts([],0,[0]*759):
        if not M.contains(P(g)):
            mg.append(g); M=group(mg)
            if M.order()==244823040: break
assert M.order()==244823040
M23=M.stabilizer(23)
M22=M23.stabilizer(22)
sw=a.translate(tab(c)).translate(tab(inv(a)))
assert (sw[22],sw[23])==(23,22)
G23=reduced([raw(g) for g in M23.generators])
G22=reduced([raw(g) for g in M22.generators])
G22a=G22+[sw]
assert [group(g).order() for g in (G23,G22,G22a)]==[10200960,443520,887040]

def scores(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C
    a=[k-c[i]-b[i] for i in range(d+1)]
    x=s.Symbol('x')
    def Q(e): return s.Poly(e,x,domain=s.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1):
        f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    roots=sorted((l,r,h) for h,e in g.factor_list()[1]
                 for (l,r),m in h.intervals(eps=s.Rational(1,10**9)))
    assert len(roots)==d+1 and roots[-1][:2]==(k,k)
    assert all(roots[j][1]<roots[j+1][0] for j in range(d))
    l,r,h=roots[-2]; u=[Q(1),Q(x/k)]
    for j in range(1,d):
        u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j]))).rem(h))
    def sign(q):
        q=q.rem(h)
        if q.is_zero: return 0
        L,R=l,r
        while True:
            lo=hi=0
            for v in q.all_coeffs():
                pr=(lo*L,lo*R,hi*L,hi*R)
                lo,hi=min(pr)+v,max(pr)+v
            if lo>0: return 1
            if hi<0: return -1
            L,R=h.refine_root(L,R,eps=(R-L)/4)
    def D(i,j): return i*i*(1-u[j])-j*j*(1-u[i])
    return (str(h.as_expr()),str((l,r)),
            [(i,sign(D(i,d-1)),sign(D(i,d))) for i in range(d//2+1,d-1)])

def screen(name,states,trans,edges,gs,order,rbound):
    n=len(states); target,rem=divmod(order,n)
    assert not rem
    trg=[tab(g) for g in gs]; H=group([]); hg=[]
    for i,row in enumerate(edges):
        if H.order()==target: break
        for tg,j in zip(trg,row):
            h=trans[i].translate(tg).translate(tab(inv(trans[j])))
            if h!=I and not H.contains(P(h)):
                assert action(h)(states[0])==states[0]
                hg.append(h); H=group(hg)
                if H.order()==target: break
    assert H.order()==target
    index={v:i for i,v in enumerate(states)}
    hh=[action(h) for h in hg]
    lab=[-1]*n; reps=[]; sizes=[]
    for i in range(n):
        if lab[i]>=0: continue
        r=len(reps); reps.append(i); lab[i]=r; q=[i]
        for j in q:
            for f in hh:
                v=index[f(states[j])]
                if lab[v]<0: lab[v]=r; q.append(v)
        sizes.append(len(q))
    r=len(reps)
    ident=(name,states[0],n,target,r)
    if r<6 or r>rbound:
        print(ident,"low rank" if r<6 else "rank exceeds irreducible count bound",flush=True)
        return
    T=np.zeros((r,r,r),dtype=np.int64); star=[]
    labs=np.array(lab,dtype=np.int64)
    for j,y in enumerate(reps):
        F=action(inv(trans[y]))
        v=np.fromiter((lab[index[F(w)]] for w in states),np.int64,count=n)
        star.append(int(v[0]))
        T[:,j,:]=np.bincount(v*r+labs,minlength=r*r).reshape(r,r)
    assert all(star[star[i]]==i for i in range(r))
    assert np.all(T.sum(axis=2)==np.array(sizes)[:,None])
    if not all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2)):
        print(ident,"noncommutative",flush=True)
        return
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    mats=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]
    def visit(A,start,chosen):
        dist=[-1]*r; dist[0]=0; q=[0]
        for y in q:
            for z in np.flatnonzero(A[y]):
                if dist[z]<0: dist[z]=dist[y]+1; q.append(int(z))
        d=max(dist)
        if len(q)==r and d<=4:
            counts["diam<=4"]+=1<<(len(blocks)-start)
            return
        if len(q)<r:
            counts["disconnected"]+=1
        else:
            counts["connected d>=5"]+=1
            B=[]; C=[]
            for i in range(d+1):
                layer=[j for j in range(r) if dist[j]==i]
                vals=A[layer]@np.array([[int(t==dist[z]) for t in (i-1,i,i+1)]
                                        for z in range(r)],dtype=np.int64)
                if np.any(vals!=vals[0]): break
                if i: C.append(int(vals[0,0]))
                if i<d: B.append(int(vals[0,2]))
            else:
                found.append(([states[reps[i]] for j in chosen for i in blocks[j]],B,C,scores(B,C)))
        for j in range(start,len(blocks)):
            visit(A+mats[j],j+1,chosen+(j,))
    visit(np.zeros_like(T[0]),0,())
    assert sum(counts.values())==1<<len(blocks)
    print(ident,"EXHAUSTED; subdegrees",sizes,"blocks",len(blocks),
          "including empty",dict(counts),"DR survivors",found,flush=True)

def mask(C): return sum(1<<i for i in C)
sets4=[mask(C) for C in combinations(range(24),4)]
sextets=sorted({tuple(sorted([t]+[t^w for w in O if t&w==t])) for t in sets4})
trios=sorted({tuple(sorted((u,v,ALL^u^v))) for i,u in enumerate(O) for v in O[i+1:] if u&v==0})
assert (len(sextets),len(trios))==(1771,3795)
for name,gs,order,nfree,rbound in [
    ("M23",G23,10200960,23,17),("M22",G22,443520,22,12),
    ("M22:2",G22a,887040,22,24)]:
    # The last rank bound follows by Clifford theory from k(M22)=12.
    fs=[action(g) for g in gs]; ts=[tab(g) for g in gs]
    for label,objects in [
        ("octads",[(w,) for w in O]),("dodecads",[(w,) for w in W]),
        ("dodecad partitions",[(w,ALL^w) for w in W if w<ALL^w]),
        ("sextets",sextets),("trios",trios),
        ("pairs",[(mask(C),) for C in combinations(range(nfree),2)]),
        ("triples",[(mask(C),) for C in combinations(range(nfree),3)]),
        ("tetrads",[(mask(C),) for C in combinations(range(nfree),4)])]:
        remaining=set(objects)
        while remaining:
            base=min(remaining); states=[base]; index={base:0}; trans=[I]; edges=[]
            for i,z in enumerate(states):
                row=[]
                for f,t in zip(fs,ts):
                    w=f(z); j=index.get(w)
                    if j is None:
                        j=len(states); states.append(w); index[w]=j; trans.append(trans[i].translate(t))
                    row.append(j)
                edges.append(row)
            assert all(z in remaining for z in states)
            remaining.difference_update(states)
            screen(name+"/"+label,states,trans,edges,gs,order,rbound)
```
