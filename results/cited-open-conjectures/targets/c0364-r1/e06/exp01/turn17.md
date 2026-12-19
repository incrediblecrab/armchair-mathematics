```python
import itertools as it, json, pathlib, tempfile, time, threading, hashlib
from collections import Counter, defaultdict
import numpy as np
from pysat.solvers import Solver
from pysat.formula import CNF

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8prefix_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Test all seven prefix deficits independently in {1,2}, with NO bound
# on the input gaps. At fixed deficits, count distinct hive paths by a
# threshold circuit, not by assuming an extremal choice of anchor.
def horns():
    rows=[]
    for r in range(1,8):
        sh={tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(8),r)}
        for l,I in sh.items():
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
                        h=np.zeros(24,dtype=np.int16)
                        h[list(I)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=horns()
assert len(H)==8499
def boundary(g,d):
    l,m=[np.r_[np.cumsum(x[::-1])[::-1],0] for x in np.reshape(g,(2,7))]
    return np.array([l,m,l+m+np.diff(np.r_[0,-np.array(d),0])])
G=np.column_stack([boundary(e,[0]*7).ravel() for e in np.eye(14,dtype=int)])
HC=(H@G).astype(np.int16)
assert HC.min()>=0

V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
D=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r)
D=np.array(D,dtype=int)
zero=(0,)*8
def distributions(j,h):
    for slots in it.combinations_with_replacement(range(j),h):
        yield tuple(slots.count(k) for k in range(8))

def graph(delta):
    # d[j,k] is content mu_k not yet used after row j (k<=j).
    # Its sum is delta_j because a ballot tableau uses no k>j there.
    # Row j has d[j-1,k]-d[j,k] copies of k<j. Its diagonal
    # multiplicity is mu_j-d[j,j], nonnegative by the ballot chain
    # down to row 8 (mu_8=0). Paths and integral hives are bijective.
    stages=[]; nodes=[(zero,zero)]
    for j in range(1,9):
        nxt=list(distributions(j,delta[j-1] if j<8 else 0))
        out=[]; idx={}
        for src,(pp,p) in enumerate(nodes):
            for d in nxt:
                if any(d[k]>p[k] for k in range(j-1)): continue
                req=[]
                if j>=2:
                    # Column strictness of row j versus j-1, for
                    # cutoffs 1,...,j-1. The last cutoff is nu_j<=nu_{j-1}.
                    lam=max(0,max(sum(p[:k])-sum(d[:k])-sum(pp[:k-1])+sum(p[:k-1])
                                  for k in range(1,j)))
                    if lam: req.append((j-2,lam))
                    for k in range(j-1):
                        v=p[k]-d[k+1]
                        if v>0: req.append((7+k,v))
                assert all(1<=n<=max(delta) for i,n in req)
                key=(p,d) if j!=8 else (zero,zero)
                if key not in idx: idx[key]=len(idx)
                out.append((src,idx[key],tuple(req),d))
        stages.append((len(idx),out))
        nodes=list(idx)
    return stages

def paths(stages,g,cap):
    dp=[[(zero,)]]
    for n,edges in stages:
        nxt=[[] for _ in range(n)]
        for a,b,needs,d in edges:
            if all(g[i]>=z for i,z in needs):
                nxt[b].extend(w+(d,) for w in dp[a][:cap-len(nxt[b])])
        dp=nxt
    return dp[0]

def check_hives(ws,B):
    l,m,n=B
    L=np.r_[0,l.cumsum()]; M=np.r_[0,m.cumsum()]
    hh=[np.array([L[j]+M[i]-sum(w[j][:i]) for i,j in V]) for w in ws]
    for h in hh:
        assert np.min(D@h)>=0
        for side,part in zip(([ix[0,j] for j in range(9)],[ix[j,8] for j in range(9)],
                               [ix[j,j] for j in range(9)]),B):
            assert np.array_equal(np.diff(h[side]),part)
    assert len(set(map(tuple,hh)))==len(ws)
    return [h.tolist() for h in hh]

def test(delta,bound=3,secs=4,verify=False):
    st=time.monotonic(); stages=graph(delta); K=max(delta); STOP=bound+1
    name="".join(map(str,delta))+"-lt"+str(STOP)
    cuts=[]; cnf=[]; T=1; top=1+14*K
    def bit(i,k):
        assert 1<=k<=K
        return 2+K*int(i)+int(k)-1
    def fresh():
        nonlocal top
        top+=1; return top
    def cl(xs): cnf.append(list(map(int,xs)))
    cl([T])
    for i in range(14):
        for k in range(2,K+1): cl([-bit(i,k),bit(i,k-1)])
    dp=[[T]]
    def merge(a,b):
        q=[fresh() for _ in range(min(STOP,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(min(len(b),STOP-i)+1):
                if i+j:
                    cl(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[q[i+j-1]])
        return q
    for cnt,edges in stages:
        ins=[[] for _ in range(cnt)]
        for src,dst,needs,_ in edges:
            cond=[bit(i,z) for i,z in needs]
            vals=dp[src]
            if cond:
                q=[fresh() for _ in vals]
                for n,v in zip(q,vals): cl([-k for k in cond]+[-v,n])
            else: q=vals
            ins[dst].append(q)
        dp=[]
        for xs in ins:
            assert xs
            while len(xs)>1:
                xs=[merge(xs[i],xs[i+1]) if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
            dp.append(xs[0])
    if len(dp[0])>=STOP: cl([-dp[0][STOP-1]])

    off=boundary(np.zeros(14,dtype=int),delta).ravel()
    const=H@off
    BIG=32
    assert BIG>max(abs(const))+1 and BIG>2*max(delta)+2
    # For any cell of clipped input gaps, replacing every ">=K" by
    # BIG simultaneously maximizes feasibility of every Horn-strict
    # and wall-cost test in the following sense: all nonzero slopes
    # are positive integers and BIG alone exceeds any constant loss.
    # Counts of paths are unchanged throughout the sorted part of a cell.
    reasons=Counter(); found=None; status="budget"; replay=False
    limit=time.monotonic()+secs
    with Solver(name="g4",bootstrap_with=cnf) as sat:
        def addcut(lits,reason,cert):
            c=sorted(set(lits))
            cl(c); sat.add_clause(c)
            cuts.append([reason,cert,c]); reasons[reason]+=1
        while time.monotonic()<limit:
            sat.conf_budget(3000); ans=sat.solve_limited()
            if ans is None: continue
            if ans is False: status="UNSAT"; break
            md=set(sat.get_model())
            g=np.array([sum(bit(i,k) in md for k in range(1,K+1)) for i in range(14)])
            a=np.where(g==K,BIG,g)
            hv=HC@a+const
            B=boundary(a,delta); gaps=-np.diff(B,axis=1)
            bad=np.flatnonzero(hv<1)
            if len(bad):
                # If this Horn row fails, some strictly-increasing input
                # coordinate must cross its next level. Already-capped
                # coordinates cannot occur in a failing row.
                seen=set()
                for r in bad:
                    jj=np.flatnonzero(HC[r])
                    assert all(g[i]<K for i in jj)
                    key=tuple(bit(i,g[i]+1) for i in jj)
                    if key not in seen:
                        addcut(key,"Horn",[int(r),a[jj].tolist()]); seen.add(key)
                continue
            if np.min(gaps)<0:
                for j in np.flatnonzero(gaps[2]<0):
                    assert g[j]<K and g[7+j]<K
                    addcut([bit(j,g[j]+1),bit(7+j,g[7+j]+1)],"output gap",
                           [int(j),int(g[j]),int(g[7+j])])
                continue
            # One necessary clause for each collection of 10 equal
            # pairs on a side, or 14 overall. Their equality intervals
            # cannot all remain closed in an admissible boundary.
            eq=[[] for _ in range(3)]
            for k in range(3):
                for i in range(7):
                    ss=set()
                    for j in range(i,7):
                        if gaps[k,j]: break
                        cols=[7*k+j] if k<2 else [j,7+j]
                        assert all(g[z]<K for z in cols)
                        ss.update(bit(z,g[z]+1) for z in cols)
                        eq[k].append((tuple(sorted(ss)),(k,i,j)))
            def costcut(items,n):
                keep=sorted(items,key=lambda q:(len(q[0]),q[1]))[:n]
                addcut([v for s,e in keep for v in s],"cost",[[*e] for s,e in keep])
            if max(map(len,eq))>9 or sum(map(len,eq))>13:
                for e in eq:
                    if len(e)>=10: costcut(e,10)
                if sum(map(len,eq))>=14: costcut(sum(eq,[]),14)
                continue
            ws=paths(stages,g,STOP)
            assert len(ws)<=bound and np.min(H@B.ravel())>=1
            found=dict(B=B.tolist(),g=g.tolist(),costs=list(map(len,eq)),count=len(ws),
                       h=check_hives(ws,B))
            status="survivor"; break
    if status=="UNSAT" and verify and time.monotonic()<start+260:
        with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as pf:
            timer=threading.Timer(3,pf.interrupt); timer.start()
            try: answer=pf.solve_limited(expect_interrupt=True)
            finally: timer.cancel()
            if answer is False:
                lines=[s for s in (pf.get_proof() or []) if s.strip() and not s.startswith("d")]
                if not lines or lines[-1].strip()!="0": lines.append("0")
                replay=True
                with Solver(name="m22",bootstrap_with=cnf) as ck:
                    for s in lines:
                        z=list(map(int,s.split())); assert z.pop()==0
                        if ck.propagate(assumptions=[-u for u in z])[0]:
                            replay=False; break
                        ck.add_clause(z)
                if replay:
                    data=("\n".join(lines)+"\n").encode()
                    (work/(name+".rup")).write_bytes(data)
                    CNF(from_clauses=cnf).to_file(str(work/(name+".cnf")))
    # DP clauses are deterministic from delta and STOP; save all other
    # clauses verbatim, not merely a count of the failed boxes.
    (work/(name+".json")).write_text(json.dumps(dict(delta=delta,bound=bound,cuts=cuts,
        status=status,checked=replay,survivor=found),separators=(",",":")))
    return status,replay,found,dict(reasons),len(cnf)

# Reflection of the prefix axis is implemented by contragredient duality
# on BOTH inputs and the output. It preserves all wall costs and all
# stretch counts. Count reported profiles as ordered, not modulo reversal.
profiles=sorted({min(d,d[::-1]) for d in it.product((1,2),repeat=7)},
                key=lambda x:(sum(x),x))
out={}; nchecked=0; nsolved=0; examples=[]
for k,d in enumerate(profiles):
    if time.monotonic()>start+246: break
    ans,pf,obj,c,nc=test(d,3,2.4,True)
    mult=1+(d!=d[::-1])
    out["".join(map(str,d))]=[ans,pf,c,nc]
    if ans=="UNSAT": nsolved+=mult
    if pf: nchecked+=mult
    if ans=="survivor":
        print("EXACT SURVIVOR; dimension check needed",d,obj,flush=True); examples.append(obj); break
    if k%10==0 or ans!="UNSAT":
        print("prefix profile",d,ans,"RUP checked",pf,"cuts",c,"clauses",nc,
              "ordered coverage",nsolved,"seconds",round(time.monotonic()-start,1),flush=True)
print("independent prefix box [1,2]^7: classes attempted",len(out),"/",len(profiles),
      "ordered profiles excluded",nsolved,"/128, independently RUP-checked",nchecked,flush=True)
# If time permits, locate the sharp minimum in the all-one shell.
if nsolved and not examples and time.monotonic()<start+235:
    for bound in range(4,17):
        if time.monotonic()>start+253: break
        ans,pf,obj,c,nc=test((1,)*7,bound,4,True)
        print("all-one shell count <=",bound,ans,"checked",pf,flush=True)
        if obj:
            print("attained fiber",obj["B"],"costs",obj["costs"],"exact count",obj["count"],flush=True)
            break
        if ans!="UNSAT": break
(work/"summary.json").write_text(json.dumps(out,separators=(",",":")))
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
