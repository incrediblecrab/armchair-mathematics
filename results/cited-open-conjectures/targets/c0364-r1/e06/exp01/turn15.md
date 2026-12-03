```python
import itertools as it, json, pathlib, tempfile, time, threading, hashlib
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from pysat.solvers import Solver
from pysat.formula import CNF

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8kernel_",dir=".")).resolve()
print("audit directory",work,flush=True)
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
I=[p for p in V if 0<p[0]<p[1]<8]
D=[]; edges=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r); edges.append(P[:2])
D=np.array(D,dtype=np.int64); A=D[:,[ix[p] for p in I]].copy()
sides=[[ix[0,j] for j in range(9)],[ix[j,8] for j in range(9)],[ix[j,j] for j in range(9)]]
P=np.concatenate([np.diff(np.eye(45,dtype=np.int64)[v],axis=0) for v in sides])
pair={(D[a]+D[b]).tobytes():(a,b) for a,b in it.combinations(range(84),2)}
walls=[pair[(P[k+i]-P[k+i+1]).tobytes()] for k in (0,8,16) for i in range(7)]
def rational(x):
    q=[Fraction(float(v)).limit_denominator(100000) for v in x]
    d=lcm(*(v.denominator for v in q))
    return np.array([int(v*d) for v in q],dtype=object),d
def horns():
    rows=[]
    for r in range(1,8):
        sh={tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(8),r)}
        for l,B in sh.items():
            for n,K in sh.items():
                if any(a>b for a,b in zip(l,n)): continue
                cells=[(i,j) for i in range(r) for j in range(n[i],l[i],-1)]
                g=[[0]*10 for _ in range(r)]; u=[0]*r; cnt=Counter()
                def visit(e):
                    if e==len(cells):
                        cnt[tuple(u)]+=1
                        return
                    i,j=cells[e]
                    for q in range(1+(g[i-1][j] if i else 0),min(i+1,g[i][j+1] or r)+1):
                        if u[q-1]>=8-r or (q>1 and u[q-2]<=u[q-1]): continue
                        g[i][j]=q; u[q-1]+=1; visit(e+1); u[q-1]-=1; g[i][j]=0
                visit(0)
                for m,c in cnt.items():
                    if c==1:
                        h=np.zeros(24,dtype=np.int64)
                        h[list(B)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=horns()
assert len(H)==8499
hc=[]
with (work/"horn.jsonl").open("x") as f:
    for row,w in zip(H,H@P):
        lp=linprog(np.zeros(84),A_eq=D.T,b_eq=w,bounds=(0,None),method="highs")
        assert lp.success
        y,d=rational(lp.x)
        assert np.all(y>=0) and np.array_equal(y@D,d*w)
        nz=np.flatnonzero(y)
        hc.append(tuple(map(int,nz)))
        print(json.dumps([row.tolist(),d,[(int(k),int(y[k])) for k in nz]]),file=f)
bal=[]
for p in I:
    seen={}
    for a,b in it.combinations([r for r,e in enumerate(edges) if p in e],2):
        key=(D[a]+D[b]).tobytes()
        if key in seen: bal.append((a,b,*seen[key]))
        else: seen[key]=(a,b)

K=3
def bit(r,j): return 84*(int(j)-1)+int(r)+1
def pat_run(masks,sec,proofsec):
    label="-".join(map(str,masks)); end=min(start+263,time.monotonic()+sec)
    posmask=[(m>>i)&1 for m in masks for i in range(7)]
    init=sorted({r for b,w in zip(posmask,walls) if not b for r in w})
    G0=D[init]; k=len(init)
    # Determine all forced zero rhombi, simultaneously, over REAL hives.
    lp=linprog(np.r_[np.zeros(45),-np.ones(84)],A_ub=np.c_[-D,np.eye(84)],b_ub=np.zeros(84),
               A_eq=np.c_[G0,np.zeros((k,84))] if k else None,b_eq=np.zeros(k) if k else None,
               bounds=[(None,None)]*45+[(0,1)]*84,method="highs")
    assert lp.success
    x,_=rational(lp.x[:45]); coef,_=rational(np.r_[-lp.ineqlin.marginals,lp.eqlin.marginals])
    gx=D@x; y=coef[:84]
    assert np.all(gx>=0) and np.all(gx[init]==0) and min(y)>=0
    assert np.all(y@D+coef[84:]@G0==0) and np.all((gx==0)==(y>0))
    zero=np.flatnonzero(gx==0); free=np.flatnonzero(gx>0); zset=set(map(int,zero))
    basis=Matrix(A[zero]).nullspace() if len(zero) else list(map(Matrix,np.eye(21,dtype=int)))
    B=np.array([[int(v*lcm(*(int(t.q) for t in b))) for v in b] for b in basis],dtype=np.int64)
    dim=len(B)
    assert np.all(B@A[zero].T==0)
    # Search in the forced-equality kernel, not the 21-dimensional ambient
    # cube. The catalogue need not be exhaustive: only affirmative move
    # certificates are used in deriving clauses.
    rad=2 if dim<=8 else 1
    N=(2*rad+1)**dim
    if N>1000000:
        print(label,"catalogue exceeds setup cap",dim,flush=True)
        return "setup cap"
    F=B@A.T
    banks=[]
    for lo in range(0,N,4096):
        ids=np.arange(lo,min(lo+4096,N)); coeff=np.array([(ids//(2*rad+1)**i)%(2*rad+1)-rad for i in range(dim)]).T
        au=coeff@F; t=np.maximum(0,-au)
        use=np.flatnonzero((t.max(axis=1)<=K)&(t.max(axis=1)>0))
        c=coeff[use]; t=t[use]; us=c@B
        orient=np.where(us.sum(axis=1)!=0,us.sum(axis=1),us[np.arange(len(us)),np.argmax(us!=0,axis=1)])
        rec=np.empty(len(c),dtype=[("c","i1",(dim,)),("key","<i2"),("pos","?"),("bits","<u8",(2*K,))])
        rec["c"]=c; rec["key"]=t.sum(axis=1); rec["pos"]=orient>0
        for j in range(1,K+1):
            pack=np.zeros((len(c),16),dtype="u1")
            pack[:,:11]=np.packbits(t>=j,axis=1,bitorder="little")
            rec["bits"][:,2*j-2:2*j]=pack.view("<u8")
        banks.append(rec)
    cat=np.concatenate(banks); del banks
    cat=cat[np.argsort(cat["key"],kind="stable")]
    bits=cat["bits"].T.copy(); pos=cat["pos"].copy()
    print(label,"forced rhombi",len(zero),"kernel dimension",dim,"moves",len(cat),flush=True)
    sat=Solver(name="g4"); cnf=[]; data=[]; balances=[]; learned=set(); state=[None,None]; top=84*K
    def fresh():
        nonlocal top
        top+=1
        return top
    def cl(c):
        c=list(map(int,c)); cnf.append(c); sat.add_clause(c)
    for r in range(84):
        for j in range(2,K+1): cl([-bit(r,j),bit(r,j-1)])
    for r in zero: cl([-bit(r,1)])
    for b,(i,j) in zip(posmask,walls):
        if b: cl([bit(i,1),bit(j,1)])
    mins=[]
    for cc in sorted(set(frozenset(r for r in c if r not in zset) for c in hc),key=lambda c:(len(c),sorted(c))):
        if not any(z<=cc for z in mins): mins.append(cc); cl([bit(r,1) for r in sorted(cc)])
    for a,b,c,d in bal:
        for i,j,k,l in ((a,b,c,d),(c,d,a,b)):
            for n in range(1,2*K):
                for v in range(max(0,n-K),min(n,K)+1):
                    for w in range(max(0,n-K),min(n,K)):
                        cl(([-bit(i,v)] if v else [])+([-bit(j,n-v)] if v<n else [])+
                           [bit(k,w+1),bit(l,n-w)])
    def learn(idx):
        idx=int(idx)
        if idx in learned: return
        u=cat["c"][idx].astype(np.int64)@B
        order=int(u.sum()) or int(u[np.flatnonzero(u)[0]])
        assert (order>0)==pos[idx]
        t=np.maximum(0,-A@u); assert 1<=max(t)<=K and not any(t[zero])
        cc=[-bit(r,t[r]) for r in np.flatnonzero(t)]
        if order>0: cl(cc)
        else:
            f,b,c=fresh(),fresh(),fresh()
            cl([f,*cc]); cl([-f,b])
            one,two=state
            if one is not None: cl([-one,b]); cl([-one,-f,c])
            if two is not None: cl([-two,c]); cl([-two,-f])
            state[:]=b,c
        learned.add(idx); data.append(u.tolist())
    for i in range(np.searchsorted(cat["key"],6,side="right")): learn(i)
    stats=Counter(); reason="time budget"; stall=None
    while time.monotonic()<end:
        sat.conf_budget(3000); ans=sat.solve_limited()
        if ans is None: continue
        if not ans:
            reason="unsat"; break
        model=set(sat.get_model())
        s=np.array([sum(bit(r,j) in model for j in range(1,K+1)) for r in range(84)])
        vv=[]
        for j in range(1,K+1):
            m=sum(1<<int(i) for i in np.flatnonzero(s>=j))
            vv.extend((m&((1<<64)-1),m>>64))
        forbid=~np.array(vv,dtype=np.uint64)
        ok=np.zeros(len(cat),dtype=np.uint64)
        for j in range(len(forbid)): ok|=bits[j]&forbid[j]
        ok=ok==0
        plus=np.flatnonzero(ok&pos)[:8]; minus=np.flatnonzero(ok&~pos)[:8]
        if len(plus) or len(minus)>=3:
            before=len(learned)
            for i in it.chain(plus,minus): learn(i)
            assert len(learned)>before
            if not len(plus):
                U=np.array([cat["c"][i].astype(np.int64)@B for i in minus[:3]])
                t=np.maximum(0,-(U@A.T).min(axis=0))
                assert np.all(s>=t) and len({tuple(v) for v in U})==3
                cl([-bit(k,t[k]) for k in np.flatnonzero(t)])
                balances.append(["triple",U.tolist()])
            stats["move rounds"]+=1
            continue
        lo=np.flatnonzero(s<K); hi=np.flatnonzero(s==K)
        dual=linprog(np.zeros(84),A_eq=np.vstack((D.T,s)),b_eq=[0]*45+[1],
                     bounds=[(0,None) if t==K else (None,None) for t in s],method="highs")
        if dual.status==2:
            lp=linprog(np.zeros(45),A_eq=D[lo],b_eq=s[lo],
                       A_ub=-D[hi] if len(hi) else None,b_ub=-s[hi] if len(hi) else None,
                       bounds=(None,None),method="highs")
            assert lp.success
            h,den=rational(lp.x); S=D@h
            assert np.all(S>=den*s) and np.all(S[lo]==den*s[lo])
            stall=dict(h=h.tolist(),den=den,levels=s.tolist(),boundary=(P@h).reshape(3,8).tolist())
            reason="realizable levels; catalogue inconclusive"; break
        assert dual.success
        y,d=rational(dual.x)
        assert not any(y@D) and all(y[k]>=0 for k in hi) and y@s==d
        bound=s.copy(); margin=int(y@s)
        for k in sorted(np.flatnonzero(y),key=lambda j:abs(y[j])):
            if y[k]>0:
                dec=min(int(s[k]),(margin-1)//int(y[k])); bound[k]-=dec; margin-=dec*int(y[k])
            else:
                inc=min(K-1-int(s[k]),(margin-1)//int(-y[k])); bound[k]+=inc; margin+=inc*int(y[k])
        assert y@bound==margin>0
        cl([-bit(k,bound[k]) for k in np.flatnonzero(y>0) if bound[k]]+
           [bit(k,bound[k]+1) for k in np.flatnonzero(y<0)])
        balances.append(["dependence",y.tolist(),bound.tolist()]); stats["balance rounds"]+=1
    sat.delete()
    CNF(from_clauses=cnf).to_file(str(work/(label+".cnf")))
    checked=None
    if reason=="unsat" and proofsec>0:
        with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as pf:
            tm=threading.Timer(proofsec,pf.interrupt); tm.start()
            try: ans=pf.solve_limited(expect_interrupt=True)
            finally: tm.cancel()
            if ans is False:
                lines=[z for z in pf.get_proof() or [] if z.strip() and not z.startswith("d")]
                if not lines or lines[-1].strip()!="0": lines.append("0")
                blob=("\n".join(lines)+"\n").encode(); (work/(label+".rup")).write_bytes(blob)
                checked=True
                with Solver(name="m22",bootstrap_with=cnf) as ck:
                    for z in lines:
                        lits=list(map(int,z.split())); assert lits.pop()==0
                        if time.monotonic()>start+278 or ck.propagate(assumptions=[-x for x in lits])[0]:
                            checked=False; break
                        ck.add_clause(lits)
                print(label,"RUP additions",len(lines),"checked",checked,"sha256",hashlib.sha256(blob).hexdigest(),flush=True)
    rec=dict(masks=masks,init=init,zero=zero.tolist(),primal=x.tolist(),dual=coef.tolist(),
             moves=data,extra=balances,status=reason,checked=checked,stall=stall)
    (work/(label+".json")).write_text(json.dumps(rec,separators=(",",":")))
    print(label,reason,"rounds",dict(stats),"learned",len(learned),"Horn support clauses",len(mins),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if stall: print("model for exact follow-up",stall,flush=True)
    return reason

out={}
for p,secs,pf in [((26,42,42),55,9),((41,42,42),55,9),
                  ((21,42,42),23,4),((22,42,42),23,4),((37,42,42),23,4),
                  ((38,42,42),23,4),((42,42,42),23,4)]:
    if time.monotonic()>start+245: break
    out[str(p)]=pat_run(p,secs,pf)
print("all-margin results",out,flush=True)
```
