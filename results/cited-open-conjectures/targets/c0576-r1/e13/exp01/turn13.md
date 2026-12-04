```python
import itertools as it, math
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# A characteristic-zero escape test for the remaining slices. Lift the
# 0/1 cube over Z_(2): exactly one parallel pair of AG planes breaks.
# In each broken plane keep its point center as the intersection of a
# chosen triple. This lifts every retained line center if the omitted
# vertex is isolated in the graph of retained edges on that plane.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
U=np.eye(107,dtype=np.int64); a=U[0]; v=dict(zip(E+H,U[1:43])); mu=U[43:51]
z={(p,t):U[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
cols=np.array([[1,(p&1)>0,(p&2)>0,(p&4)>0] for p in range(8)],dtype=int)
def det4(mat):
    return sum((-1)**sum(s[i]>s[j] for i,j in it.combinations(range(4),2))*
               math.prod(int(mat[i,s[i]]) for i in range(4)) for s in it.permutations(range(4)))
dets={m:det4(cols[pts(m)]) for m in range(256) if m.bit_count()==4}
broken=[m for m in H if dets[m]]
assert len(broken)==2 and sum(broken)==255 and all(abs(dets[m])==1 for m in dets if m not in H)
print("lift broken plane masks and signed determinants:",[(m,dets[m]) for m in broken],flush=True)

# Over the special fiber discard any height-one line whose strict
# transform after all point blowups has nonnegative degree a-sum c_H.
# The pushdown is nef (test the disjoint centers and all other curves),
# stays big, and has the SAME P, since C2(1)=C3(1)=0. Thus a line need
# be retained only if b>=2 OR sum c_H>=a+1. Both alternatives imply
# b>=1. A bad graph must cover four vertices on at least one side of
# each of the seven parallel pairs. A minimal cover is a matching or star.
base=[]; br=[]
def cut(x,d=0):base.append(x);br.append(d)
cut(a,4);cut(a-sum(mu))
for m in E+H:cut(sum(mu[p] for p in pts(m))-v[m])
neg={e:sum(v[h] for h in H if h&e==e)-a for e in E}
for h in H:
    cut(a-v[h],3)
    for p in pts(h):cut(v[h]-sum(v[e] for e in E if e&h==e and e>>p&1))
    for e in E:
        if e&h==e and e<(h^e):cut(v[h]-v[e]-v[h^e])
for e in E:cut(2*v[e]-neg[e])
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-v[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-v[h])
prior=[]
for l in range(4):
    for ss in it.combinations(E+H,l):
        use=sum(t.bit_count() for t in ss)
        if use==len({p for t in ss for p in pts(t)}):
            key=0 if l==0 else 1 if l==1 else 4 if all(t in E for t in ss) and l==2 else 5 if l==2 else 8
            prior.append((key,a-sum(v[t] for t in ss),(3*(8-use)+3)//4))
covers={}
for h in H:
    ed=[e for e in E if e&h==e]
    covers[h]=[tuple(s) for l in (2,3) for s in it.combinations(ed,l)
               if len({p for e in s for p in pts(e)})==4 and
               all(len({p for e in s if e!=t for p in pts(e)})<4 for t in s)]
    assert len(covers[h])==7
pairs=[(h,255^h) for h in H if h<(255^h)]
def dual(T,rhs,goal,rr):
    y=-rr.ineqlin.marginals; ids=np.flatnonzero(y>1e-10)
    ff=[Fraction(y[j]).limit_denominator(10000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff)); assert den<10**9
    yy=np.zeros(len(y),dtype=np.int64); yy[ids]=[int(f*den) for f in ff]
    assert np.all(T.T@yy<=goal*den)
    return Fraction(int(rhs@yy),den)
def run(orb,k,r=None,vv=None,ii=None,jj=None,limit=1200):
    rows=base.copy();vals=br.copy()
    for key,c,b in prior:
        if key<orb:rows.append(c);vals.append(b)
    def add(c,b):rows.append(c);vals.append(b)
    if orb==5:
        off=a-v[12]-v[240]
        add(v[12],2);add(v[240],4)
    elif orb==12:
        off=2*a-sum(v[h] for h in [60,204,240])
        for h in [60,204,240]:add(v[h],4)
    else:
        off=2*a-v[40]-v[204]-v[240]
        for c,b in [(a-v[192],r),(v[40],vv),(v[204]-v[192],ii),(v[240]-v[192],jj)]:
            add(c,b);add(-c,-b)
        add(v[40],2);add(v[204],4);add(v[240],4)
    add(off,k);add(-off,-k)
    B=sparse.csr_matrix(np.stack(rows)); rhs=np.array(vals)
    # First identify edges which can possibly be retained. Individually
    # finite upper bounds are exact LP duals; unbounded means no pruning.
    possible={}; optcount=0
    for e in E:
        possible[e]=[]
        for typ,c,b in [(0,v[e],2),(1,neg[e],1)]:
            rr=linprog(-c,A_ub=-B,b_ub=-rhs,bounds=(0,None),method="highs-ds")
            optcount+=1
            if rr.status==3 or (rr.success and -rr.fun>=b-1e-7):
                possible[e].append(typ)
            else:
                assert rr.success and -dual(B,rhs,-c,rr)<b
    opts=[]
    for h,j in pairs:
        pat=[s for s in covers[h]+covers[j] if all(possible[e] for e in s)]
        opts.append((h,pat))
    counts=Counter()
    def proof(required):
        ext=[];val=[]
        for e,ty in required:
            ext.append(v[e] if ty==0 else neg[e]);val.append(2 if ty==0 else 1)
        C=sparse.vstack([B,sparse.csr_matrix(np.stack(ext))],format="csr") if ext else B
        b=np.r_[rhs,val].astype(int)
        T=sparse.hstack([C,np.ones((C.shape[0],1),dtype=int)],format="csr")
        goal=np.r_[np.zeros(107,dtype=int),1]
        rr=linprog(goal,A_ub=-T,b_ub=-b,bounds=(0,None),method="highs-ds")
        assert rr.success
        counts["phase LP"]+=1
        if rr.fun>1e-8:
            assert dual(T,b,goal,rr)>0
            counts["exact exclusions"]+=1
            return None
        return rr.x[:43]
    # Try a union bound just for each parallel pair, then refine only
    # those failed lifts requiring several *simultaneous* critical edges.
    memo=set();answer=[]
    def visit(req,rem):
        if counts["phase LP"]>=limit:return "cutoff"
        key=(tuple(sorted(req.items())),tuple(rem))
        if key in memo:return "excluded"
        memo.add(key)
        sol=proof(req.items())
        if sol is None:return "excluded"
        edges=set(req)
        rem=[j for j in rem if not any(set(s)<=edges for s in opts[j][1])]
        if not rem:
            answer.append((sorted(req.items()),list(np.round(sol,4))))
            return "unresolved"
        def branches(j):
            out=set()
            for s in opts[j][1]:
                new=[e for e in s if e not in edges]
                for ty in it.product(*(possible[e] for e in new)):
                    out.add(tuple(sorted(zip(new,ty))))
            return sorted(out,key=lambda t:(len(t),t))
        js=min(rem,key=lambda j:len(branches(j)))
        for more in branches(js):
            nw=dict(req);nw.update(more)
            res=visit(nw,[j for j in rem if j!=js])
            if res!="excluded":return res
        return "excluded"
    status=visit({},list(range(7)))
    print("orbit,k,specialization",orb,k,(r,vv,ii,jj),"eligible",sum(bool(t) for t in possible.values()),
          "cover counts",[len(o) for _,o in opts],"status",status,dict(counts),
          "first unresolved retained set",answer[0][0] if answer else None,flush=True)
for k in (0,1):run(5,k)
run(12,2)
for k,sp in [(3,(6,3,3,3)),(4,(5,2,2,2)),(4,(6,2,3,3)),(4,(6,3,2,3)),
             (4,(7,3,3,4)),(4,(7,4,3,3)),(4,(8,4,4,4))]:
    run(11,k,*sp)
```
