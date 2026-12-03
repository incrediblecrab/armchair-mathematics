```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# The only two remaining canonical delayed-row classes for a common
# leading pair with both second input gaps zero. Use no width cutoff.
# Input swap permits |lambda|<=|mu|: the other four canonical classes
# were excluded without this restriction, so the convention loses none.
start=time.monotonic()
@lru_cache(maxsize=24000)
def tabs(l,m,n,cap,late=-1):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); out=[]; path=[]
    def visit(i,used,prev):
        if late>=0 and i==late+1 and used[0]>=m[0]: return
        if i==N:
            out.append(tuple(path)); return
        w=n[i]-l[i]
        caps=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        tail=[0]*(i+2)
        for k in reversed(range(i+1)): tail[k]=tail[k+1]+caps[k]
        acc=[]
        def row(k,left):
            if k>i:
                if not left:
                    path.append(tuple(acc)+(0,)*(N-i-1))
                    visit(i+1,tuple(a+b for a,b in zip(used,path[-1])),tuple(np.cumsum(acc)))
                    path.pop()
                return
            hi=min(caps[k],left)
            if i: hi=min(hi,l[i-1]-l[i]+(prev[k-1] if k else 0)-(w-left))
            for z in range(max(0,left-tail[k+1]),hi+1):
                acc.append(z); row(k+1,left-z); acc.pop()
                if len(out)==cap: break
        if w<=tail[0]: row(0,w)
    visit(0,(0,)*N,())
    return tuple(out)
def horns():
    rows=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(i in s) for i in range(8)) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(sh[a])+sum(sh[b]),()):
                if len(tabs(sh[a],sh[b],sh[c],2))==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H=horns(); assert len(H)==8499
JS=list(combinations(range(1,5),2))
edges=[(i,k) for i in range(6) for k in range(min(i+1,5))]
ix=tuple(zip(*edges)); ne=len(edges); q=5+ne
Z=np.zeros(q,dtype=np.int32); E=np.eye(q,dtype=np.int32)
def data(y,J):
    a=np.r_[y[:5][::-1].cumsum()[::-1],0]
    x=np.zeros((6,6),dtype=np.int32); x[ix]=y[5:]
    inn=a.copy(); inn[list(J)]+=1
    return a,inn,x,x.sum(0),inn+x.sum(1)
def B(y,J):
    a,inn,x,b,c=data(y,J)
    t=a[0]; s=b[0]
    return tuple(tuple(map(int,p)) for p in ((t,t,*a),(s,s,*b),(t+s-1,t+s-1,*c)))
def S(y,J):
    a,inn,x,b,c=data(y,J); r=x.cumsum(1); v=x.cumsum(0)
    return np.array(list(y[5:])+list(inn[:-1]-inn[1:])+
       [inn[i]-inn[i+1]+(r[i,k-1] if k else 0)-r[i+1,k]
        for i in range(5) for k in range(i+2)]+
       [v[i-1,k-1]-v[i,k] for k in range(1,5) for i in range(k,6)]+
       [sum(x[j+1:,0])-int(j==J[1]) for j in range(6)],dtype=np.int32)
base={J:S(Z,J) for J in JS}; F=np.array([S(e,JS[0])-base[JS[0]] for e in E]).T
def four(y,J):
    a,inn,x,b,c=data(y,J); found=[]
    for jp in JS:
        ii=a.copy(); ii[list(jp)]+=1
        for tt in tabs(tuple(ii),tuple(b),tuple(c),4-len(found),jp[1]):
            found.append((jp,tuple(int(tt[i][k]) for i,k in edges)))
        if len(found)==4: break
    return found

# Rectangles, six-edge and eight-edge transportation cycles. Also try
# an additional cycle from each accessible neighbor, before expensive
# enumeration; two-step displacements still have exact affine demands.
def cycles(J):
    out={}
    for n in (2,3,4):
        for rs in combinations(range(6),n):
            for pm in permutations(rs[1:]):
                R=(rs[0],)+pm
                opts=[range(-1,min(R[i],R[(i+1)%n],4)+1) for i in range(n)]
                for cols in product(*opts):
                    if len(set(cols))!=n: continue
                    d={}; JJ=set(J)
                    for i,k in enumerate(cols):
                        a,b=R[i],R[(i+1)%n]
                        if k==-1:
                            if a not in JJ or b in JJ: break
                            JJ.remove(a); JJ.add(b)
                        else: d[a,k]=-1; d[b,k]=1
                    else:
                        jp=tuple(sorted(JJ))
                        if jp in JS: out[jp,tuple(d.get(e,0) for e in edges)]=n
    return sorted(out,key=lambda key:(out[key],key))
def demand(j,k,d): return np.maximum(0,base[j]-base[k]-F[:,5:]@d)
moves={j:cycles(j) for j in JS}
needs={j:np.array([demand(j,k,d) for k,d in moves[j]],dtype=np.int32) for j in JS}
print("cycle pools",[(j,len(moves[j])) for j in JS],flush=True)

# Cost <=13 expressed as small covering clauses on equal adjacent gaps.
# For each side's six tail rows, joining an equality to its fixed top
# block can have cost >1. Enumerate minimal forbidden zero patterns on
# all three sides. A cardinality over equal PAIRS is also enforced.
lib=ct.CDLL(ctypes.util.find_library("z3")); ptr=ct.c_void_p; cs=ct.c_char_p
def api(n,ret,*args):
    v=getattr(lib,"Z3_"+n); v.restype=ret; v.argtypes=args; return v
cfg=api("mk_config",ptr)(); mkctx=api("mk_context",ptr,ptr)
delctx=api("del_context",None,ptr); ev=api("eval_smtlib2_string",cs,ptr,cs)
names=["x%d"%i for i in range(q)]
def lin(h):
    terms=[str(h[0])] if h[0] else []
    for a,s in zip(h[1:],names):
        if a: terms.append(s if a==1 else "(* %d %s)"%(a,s))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def compact(ar):
    den=np.gcd.reduce(np.abs(ar[:,1:]),axis=1)
    if np.any((den==0)&(ar[:,0]<0)): return None
    h=ar[den>0]//den[den>0,None]
    by={}
    for row in h:
        a=tuple(map(int,row[1:])); c=int(row[0]); by[a]=min(by.get(a,c),c)
    return [(v,)+k for k,v in sorted(by.items())]
def solve(J,budget):
    orig=np.array(sum(B(Z,J),()))
    P=np.column_stack([orig]+[np.array(sum(B(e,J),()))-orig for e in E])
    h=H@P; h[:,0]-=1
    hs=compact(h); assert hs is not None
    ha=np.array(hs,dtype=int); PP=P.reshape(3,8,q+1)
    ctx=mkctx(cfg)
    def smt(cmd): return ev(ctx,cmd.encode()).decode().strip()
    f=base[J]; cmd=["(set-option :timeout 8000)"]+["(declare-const %s Int)"%s for s in names]
    cmd+=["(define-fun s%d () Int %s)"%(i,lin(np.r_[c,a])) for i,(c,a) in enumerate(zip(f,F))]
    cmd+=["(assert (>= s%d 0))"%i for i in range(len(f))]
    cmd+=["(assert (>= x%d 0))"%i for i in range(5)]
    cost=[]; mandatory=0; gaplist=[]; gaps=[]
    for side in range(3):
        cc=[]; fixed=0
        for i,j in combinations(range(8),2):
            g=PP[side,i]-PP[side,j]
            if j==i+1:
                if np.any(g):
                    cmd.append("(assert (>= %s 0))"%lin(g))
                    gaplist.append((side,i)); gaps.append(g)
            if np.any(g): cc.append("(= %s 0)"%lin(g))
            else: fixed+=1
        cmd+=["(assert ((_ at-most %d) %s))"%(9-fixed," ".join(cc))]
        if side<2: cmd.append("(assert (>= %s 5))"%lin(PP[side,0]))
        cost.extend(cc); mandatory+=fixed
    assert mandatory==7
    cmd.append("(assert ((_ at-most %d) %s))"%(13-mandatory," ".join(cost)))
    cmd.append("(assert (>= %s 0))"%lin((PP[1]-PP[0]).sum(0)))
    D=(PP[0]+PP[1]-PP[2]).cumsum(0)
    cmd+=["(assert (>= %s %d))"%(lin(D[i]),2 if i<6 else 1) for i in range(2,7)]
    cmd+=["(assert (or "+" ".join("(>= %s 4)"%lin(D[i]) for i in range(2,7))+"))"]
    # Unit ties outside the Weyl family need NOT be ruled out.
    posted={i for i,h in enumerate(hs) if np.count_nonzero(h[1:])<=4}
    cmd+=["(assert (>= %s 0))"%lin(hs[i]) for i in sorted(posted)]
    assert smt("\n".join(cmd))==""
    # Check negative moves (lexicographically smaller tableaux) and
    # positive moves using a single evolving cardinality constraint.
    # Skip tautological slack comparisons already implied by the domain.
    lower={}
    for h in hs:
        k=tuple(h[1:]); lower[k]=max(lower.get(k,-10**9),-h[0])
    known=np.array([max(0,f[i]+lower.get(tuple(a),-10**9)) if np.any(a) else f[i]
                    for i,a in enumerate(F)])
    more=[i for i,h in enumerate(hs) if i not in posted and tuple(h[1:]) in set(map(tuple,F.tolist()))]
    assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i]) for i in more))==""
    posted.update(more)
    catalog=set(); plus=[]; batch=[]; hist=Counter(); digest=hashlib.sha256()
    zer=(0,)*ne
    def reg(k,d,need):
        key=k,tuple(d)
        if key in catalog: return False
        catalog.add(key); name="m%d"%len(catalog)
        terms=[]
        for i in np.flatnonzero(need>known):
            if not np.any(F[i]): return False
            terms.append("(>= s%d %d)"%(i,need[i]))
        t="true" if not terms else terms[0] if len(terms)==1 else "(and "+" ".join(terms)+")"
        if key<(J,zer): batch.append("(assert (not %s))"%t)
        else:
            batch.append("(define-fun %s () Bool %s)"%(name,t)); plus.append(name)
        digest.update(repr((key,tuple(map(int,need)))).encode()+b"\n")
        return True
    # Keep only the LATEST at-most row active, instead of accumulating
    # hundreds of increasingly redundant pseudo-Boolean constraints.
    def post():
        if batch: assert smt("\n".join(batch))==""; batch.clear()
    def check():
        t="(push)\n"
        if len(plus)>2: t+="(assert ((_ at-most 2) "+" ".join(plus)+"))\n"
        st=smt(t+"(check-sat)")
        vals=smt("(get-value ("+" ".join(names)+"))") if st=="sat" else None
        assert smt("(pop)")==""
        return st,vals
    for i,(k,d) in enumerate(moves[J]):
        if sum(map(abs,d))+(2 if k!=J else 0)<=4: reg(k,d,needs[J][i])
    post(); t0=time.monotonic(); status="budget"
    for it in range(5000):
        if time.monotonic()-t0>budget: break
        st,vals=check()
        if st!="sat": status=st; break
        y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",vals))),dtype=np.int32)
        assert len(y)==q
        s=f+F@y; assert min(s)>=0
        ok=np.flatnonzero(np.all(needs[J]<=s,axis=1))
        cert={moves[J][i] for i in ok}
        if len(cert)<3 and not any(k<(J,zer) for k in cert):
            for k,d in list(cert):
                sy=base[k]+F@y+F[:,5:]@d
                for j in np.flatnonzero(np.all(needs[k]<=sy,axis=1)):
                    kp,dd=moves[k][j]; dp=tuple(a+b for a,b in zip(d,dd))
                    if (kp,dp)!=(J,zer): cert.add((kp,dp))
        if len(cert)>=3 or any(k<(J,zer) for k in cert):
            new=0
            for k,d in sorted(cert): new+=reg(k,d,demand(J,k,d))
            assert new; post(); hist["local"]+=1; continue
        bad=np.flatnonzero(ha[:,0]+ha[:,1:]@y<0)
        if len(bad):
            assert not any(i in posted for i in bad)
            posted.update(bad.tolist())
            assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i]) for i in bad))==""
            hist["Horn"]+=1; continue
        ts=four(y,J)
        if len(ts)<4:
            T=B(y,J); actual=tabs(*T,4); assert len(actual)==len(ts)
            print("LOW",T,"all tableaux",actual,"double capped at 7",
                  len(tabs(*(tuple(2*a for a in b) for b in T),7)),flush=True)
            status="low"; break
        new=0
        for k,v in ts:
            d=tuple(map(int,np.array(v)-y[5:]))
            if (k,d)==(J,zer): continue
            r=demand(J,k,d); assert min(s-r)>=0
            new+=reg(k,d,r)
        assert new; post(); hist["four tableaux"]+=1
    delctx(ctx)
    print("canonical rows",tuple(i+3 for i in J),status,"certified displacements",len(catalog),
          "refinements",dict(hist),"Horn rows",len(posted),"/",len(hs),
          "SHA256",digest.hexdigest(),"seconds",round(time.monotonic()-t0,2),flush=True)
    return status

for jj,J in enumerate([(2,3),(1,2)]):
    if solve(J,(260-(time.monotonic()-start))/(2-jj))=="low": break
```
