```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Four-tableau pruning for the ray/slab search, now on ALL tail supports
# after a common leading block of exactly three. No bound on any gap.
# In rows 1,2,3 the entries are forced: mu_1-1 copies of 1,2,3,
# respectively. The three remaining low letters occupy distinct tail
# rows J, in order. Since both inputs break after row 3, removing these
# letters leaves precisely an ordinary rank-five LR tableau of shape
# gamma/(alpha+1_J) and content beta. Conversely each such tableau lifts.
start=time.monotonic()
@lru_cache(maxsize=40000)
def lr(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n)) or
        any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); cells=[(i,j) for i in range(N) for j in range(n[i]-1,l[i]-1,-1)]
    a={}; used=[0]*N; out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple(tuple(a[i,j] for j in range(l[i],n[i])) for i in range(N)))
            return
        i,j=cells[k]
        for s in range(a.get((i-1,j),-1)+1,min(i,a.get((i,j+1),N-1))+1):
            if used[s]==m[s] or (s and used[s]>=used[s-1]): continue
            used[s]+=1; a[i,j]=s; visit(k+1); del a[i,j]; used[s]-=1
            if len(out)==cap: break
    visit(0)
    return tuple(out)
def horns():
    rows=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        shapes={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(i in s) for i in range(8)) for s in S}
        by={}
        for s in S: by.setdefault(sum(shapes[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(shapes[a])+sum(shapes[b]),()):
                if len(lr(shapes[a],shapes[b],shapes[c],2))==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H=horns(); assert len(H)==8499
JS=list(combinations(range(5),3))
edges=[(i,k) for i in range(5) for k in range(min(i+1,4))]
q=len(edges)+4
Z=np.zeros(q,dtype=np.int32); E=np.eye(q,dtype=np.int32)
def unpack(y,J):
    alpha=np.array([sum(y[i:4]) for i in range(5)],dtype=np.int32)
    x=np.zeros((5,4),dtype=np.int32)
    for (i,k),v in zip(edges,y[4:]): x[i,k]=v
    inner=alpha.copy(); inner[list(J)]+=1
    beta=np.r_[x.sum(0),0]
    gamma=inner+x.sum(1)
    return alpha,inner,x,beta,gamma

def boundary(y,J,u,v):
    a,_,x,b,c=unpack(y,J)
    t=a[0]+u; s=b[0]+v
    return tuple(map(int,(t,)*3+tuple(a))),tuple(map(int,(s,)*3+tuple(b))),tuple(map(int,(t+s-1,)*3+tuple(c)))

def slack(y,J):
    a,inn,x,b,c=unpack(y,J)
    h=list(y[4:])+list(inn[:-1]-inn[1:])
    for i,k in product(range(4),range(4)):
        h.append(inn[i]-inn[i+1]+sum(x[i,:k])-sum(x[i+1,:k+1]))
    for i,k in product(range(5),range(1,4)):
        h.append(sum(x[:i,k-1])-sum(x[:i+1,k]))
    return np.array(h,dtype=np.int32)

# Transportation cycles vary the tableau while keeping its entire
# eight-row boundary fixed. Column -1 indicates membership in J.
# A move is feasible iff every original tableau slack exceeds its
# exact integer demand. Three available moves certify four tableaux.
def cycles(J,maxlen):
    ed=set(edges)|{(i,-1) for i in range(5)}
    moves={}
    for n in range(2,maxlen+1):
        for rs in combinations(range(5),n):
            for rr in permutations(rs[1:]):
                R=(rs[0],)+rr
                choices=[sorted(k for k in range(-1,4) if (R[t],k) in ed and
                                (R[(t+1)%n],k) in ed) for t in range(n)]
                for ks in product(*choices):
                    if len(set(ks))<n: continue
                    d={}; JJ=set(J)
                    for t,k in enumerate(ks):
                        i,j=R[t],R[(t+1)%n]
                        if k==-1:
                            if i not in JJ or j in JJ: break
                            JJ.remove(i); JJ.add(j)
                        else: d[i,k]=-1; d[j,k]=1
                    else:
                        v=tuple(d.get(e,0) for e in edges)
                        key=tuple(sorted(JJ)),v
                        moves[key]=None
    return list(moves)

def witness_rows(J,x):
    return tuple(tuple(([J.index(i)+1] if i in J else [])+
                       [k+4 for k in range(4) for _ in range(int(x[i,k]))]) for i in range(5))
def near(y,J):
    # Enumerate four close tableaux rather than making large jumps in a
    # large boundary: try all feasible simple cycles at depth <=3 first.
    _,_,x,_,_=unpack(y,J)
    root=(J,tuple(map(int,y[4:]))); seen={root}; wave=[root]
    for depth in range(3):
        nw=[]
        for j,v in wave:
            s=slack(np.r_[y[:4],v],j)
            for jp,d,need in moves_cache[j]:
                if np.any(need>s): continue
                vp=tuple(a+b for a,b in zip(v,d)); key=jp,vp
                if key not in seen:
                    seen.add(key); nw.append(key)
                    if len(seen)==4: return sorted(seen)
        wave=nw
    a,_,_,b,c=unpack(y,J)
    for jp in JS:
        inn=a.copy(); inn[list(jp)]+=1
        for t in lr(tuple(inn),tuple(b),tuple(c),4):
            key=jp,tuple(t[i].count(k) for i,k in edges)
            seen.add(key)
            if len(seen)==4: return sorted(seen)
    return sorted(seen)

moves_cache={}
for J in JS:
    base=slack(Z,J)
    moves_cache[J]=[(jp,d,np.maximum(0,base-slack(np.r_[[0]*4,d],jp)))
                    for jp,d in cycles(J,4)]
print("simple cycle counts",[(J,len(moves_cache[J])) for J in JS],flush=True)

# Eliminate the two leading positive gaps for the feasibility test only:
# increasing them is addition of paired columns of height three. A Horn
# inequality with positive slope can be satisfied by taking both large.
# Counts do not depend on these gaps, by the parent bijection above.
u=np.array(sum(boundary(Z,JS[0],1,0),()))-np.array(sum(boundary(Z,JS[0],0,0),()))
v=np.array(sum(boundary(Z,JS[0],0,1),()))-np.array(sum(boundary(Z,JS[0],0,0),()))
hu,hv=H@u,H@v
assert min(hu)>=0 and min(hv)>=0
HH=H[(hu+hv)==0]
print("Horn inequalities remaining after paired-column projection",len(HH),flush=True)

z=ct.CDLL(ctypes.util.find_library("z3")); ptr=ct.c_void_p; cs=ct.c_char_p
def api(n,ret,*args):
    f=getattr(z,"Z3_"+n); f.restype=ret; f.argtypes=args
    return f
cfg=api("mk_config",ptr)(); mkctx=api("mk_context",ptr,ptr)
delctx=api("del_context",None,ptr); ev=api("eval_smtlib2_string",cs,ptr,cs)
names=["x%d"%i for i in range(q)]
def lin(c,a):
    terms=[str(c)] if c else []
    for k,s in zip(a,names):
        if k: terms.append(s if k==1 else "(* %d %s)"%(k,s))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def compact(ar):
    den=np.gcd.reduce(np.abs(ar[:,1:]),axis=1)
    assert not np.any((den==0)&(ar[:,0]<0))
    h=ar[den>0]//den[den>0,None]
    by={}
    for row in h:
        a=tuple(map(int,row[1:])); c=int(row[0]); by[a]=min(by.get(a,c),c)
    return sorted((c,)+a for a,c in by.items())

def run(J,budget):
    ctx=mkctx(cfg)
    def smt(cmd): return ev(ctx,cmd.encode()).decode().strip()
    f=slack(Z,J); F=np.array([slack(e,J)-f for e in E]).T
    p=np.array(sum(boundary(Z,J,0,0),()))
    P=np.column_stack([p]+[np.array(sum(boundary(e,J,0,0),()))-p for e in E])
    h=HH@P; h[:,0]-=1
    hs=compact(h); Ha=np.array(hs,dtype=int)
    PP=P.reshape(3,8,q+1)
    cut=(PP[0]+PP[1]-PP[2]).cumsum(0)
    # Mandatory zero-block cost 9; remaining tail cost at most 4.
    cost=[]
    for side in range(3):
        for i,j in combinations(range(3,8),2):
            a=PP[side,i]-PP[side,j]
            cost.append("(ite (= %s 0) 1 0)"%lin(a[0],a[1:]))
    cmd=["(set-option :timeout 3500)"]+["(declare-const %s Int)"%s for s in names]
    cmd+=["(define-fun s%d () Int %s)"%(i,lin(c,a)) for i,(c,a) in enumerate(zip(f,F))]
    cmd+=["(assert (>= s%d 0))"%i for i in range(len(f))]
    cmd+=["(assert (>= x%d 0))"%i for i in range(4)]
    cmd+=["(assert (>= %s %d))"%(lin(row[0],row[1:]),2 if i<6 else 1)
          for i,row in enumerate(cut) if 3<=i<=6]
    cmd+=["(assert (<= (+ "+" ".join(cost)+") 4))"]
    # Partition gaps for beta follow from the ballot rule; check gamma
    # explicitly as well. Constant normals in move predicates need not
    # consume a Boolean variable.
    for side in (1,2):
        for i in range(3,7):
            a=PP[side,i]-PP[side,i+1]
            cmd.append("(assert (>= %s 0))"%lin(a[0],a[1:]))
    # Include simple projected Horn bounds up front, refine others lazily.
    posted={i for i,r in enumerate(hs) if sum(v!=0 for v in r[1:])<=3}
    cmd+=["(assert (>= %s 0))"%lin(hs[i][0],hs[i][1:]) for i in sorted(posted)]
    assert smt("\n".join(cmd))==""
    catalog={}; hist=Counter(); audit=hashlib.sha256()
    def pred(need):
        terms=[]
        for i in np.flatnonzero(need):
            if not np.any(F[i]):
                if f[i]<need[i]: return "false"
            else: terms.append("(>= s%d %d)"%(i,need[i]))
        return "true" if not terms else terms[0] if len(terms)==1 else "(and "+" ".join(terms)+")"
    def reg(jp,d,need):
        key=jp,tuple(d)
        if key in catalog: return
        name="m%d"%len(catalog)
        catalog[key]=name
        assert smt("(define-fun %s () Bool %s)"%(name,pred(need)))==""
    for jp,d,need in moves_cache[J]:
        # Elementary rectangles and cross-parent transfers for the first query.
        if sum(abs(i) for i in d)+(0 if jp==J else 2)<=4: reg(jp,d,need)
    def atmost():
        assert smt("(assert ((_ at-most 2) "+" ".join(catalog.values())+"))")==""
    atmost(); t0=time.monotonic(); status="budget"; example=None
    for it in range(1800):
        if time.monotonic()-t0>budget: break
        res=smt("(check-sat)")
        if res!="sat": status=res; break
        vals=smt("(get-value ("+" ".join(names)+"))")
        y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",vals))),dtype=np.int32)
        assert len(y)==q and min(slack(y,J))>=0
        bad=np.flatnonzero(Ha[:,0]+Ha[:,1:]@y<0)
        if len(bad):
            assert all(i not in posted for i in bad)
            posted.update(bad.tolist())
            assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i][0],hs[i][1:])
                                 for i in bad))==""
            hist["Horn refinements"]+=1; continue
        cert=near(y,J)
        if len(cert)<4:
            g=1
            while True:
                B=boundary(y,J,g,g)
                if (min(B[0][0],B[1][0])>=5 and B[2][2]>B[2][3]
                    and np.min(H@sum(B,()))>=1): break
                g*=2
            actual=lr(*B,4)
            assert len(actual)==len(cert)
            print("LOW",J,B,actual,flush=True); status="low"; break
        new=0
        for jp,vp in cert:
            d=tuple(map(int,np.array(vp)-y[4:]))
            if jp==J and not any(d): continue
            if (jp,d) not in catalog:
                need=np.maximum(0,f-slack(np.r_[[0]*4,d],jp))
                assert np.all(need<=slack(y,J))
                reg(jp,d,need); new+=1
        assert new
        atmost(); hist["four-tableau refinements"]+=1
        audit.update(repr((tuple(map(int,y)),cert)).encode()+b"\n")
        if example is None:
            g=5
            while True:
                B=boundary(y,J,g,g)
                if B[2][2]>B[2][3] and np.min(H@sum(B,()))>=1: break
                g*=2
            example=(B,tuple(witness_rows(jp,unpack(np.r_[y[:4],vp],jp)[2]) for jp,vp in cert))
    print("delayed rows",tuple(i+4 for i in J),status,dict(hist),"moves",len(catalog),
          "Horn bounds",len(posted),"/",len(hs),"SHA256",audit.hexdigest(),
          "seconds",round(time.monotonic()-t0,2),flush=True)
    if J==JS[0] and example: print("example boundary and four five-row tails",example,flush=True)
    delctx(ctx)
    return status
stats=Counter()
for J in JS:
    if time.monotonic()-start>255: break
    s=run(J,18); stats[s]+=1
    if s=="low": break
print("TOTAL parent classes",dict(stats),"seconds",round(time.monotonic()-start,2),flush=True)
```
