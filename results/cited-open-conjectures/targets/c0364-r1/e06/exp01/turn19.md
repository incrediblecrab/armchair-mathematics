```python
import gzip, hashlib, itertools as it, json, pathlib, tempfile, time
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
work = pathlib.Path(tempfile.mkdtemp(prefix="hive8prefix3_", dir=".")).resolve()
print("audit directory", work, flush=True)

# Exact path-count test of the arbitrary-anchor hypothesis, extending
# the deficit box from {1,2}^7 to {1,2,3}^7. Input gap magnitudes
# are unbounded. Keep cut witnesses and a checked propositional proof.
def hornrows():
    rows = []
    for r in range(1,8):
        sh = {tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(8),r)}
        for l,I in sh.items():
            for n,K in sh.items():
                if any(a>b for a,b in zip(l,n)): continue
                cells = [(i,j) for i in range(r) for j in range(n[i],l[i],-1)]
                g = [[0]*10 for _ in range(r)]; u = [0]*r; cnt = Counter()
                def visit(e):
                    if e == len(cells):
                        cnt[tuple(u)] += 1
                        return
                    i,j = cells[e]
                    for q in range(1+(g[i-1][j] if i else 0), min(i+1,g[i][j+1] or r)+1):
                        if u[q-1]>=8-r or (q>1 and u[q-2]<=u[q-1]): continue
                        g[i][j]=q; u[q-1]+=1; visit(e+1); u[q-1]-=1; g[i][j]=0
                visit(0)
                for m,c in cnt.items():
                    if c==1:
                        h=np.zeros(24,dtype=np.int16)
                        h[list(I)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=hornrows(); assert len(H)==8499
def boundary(g,d):
    l,m=[np.r_[np.cumsum(x[::-1])[::-1],0] for x in np.reshape(g,(2,7))]
    return np.array([l,m,l+m+np.diff(np.r_[0,-np.array(d),0])])
G=np.column_stack([boundary(e,[0]*7).ravel() for e in np.eye(14,dtype=int)])
HC=(H@G).astype(np.int16)
HD=(H@np.column_stack([boundary(np.zeros(14,dtype=int),e).ravel() for e in np.eye(7,dtype=int)])).astype(np.int16)
assert HC.min()>=0
support=(HC>0)@(1<<np.arange(14))
cols={int(m):tuple(i for i in range(14) if m>>i&1) for m in set(support)}
order=np.argsort(np.array([int(m).bit_count() for m in support]),kind="stable")
Z=(0,)*8
@lru_cache(None)
def distributions(j,s):
    return tuple(tuple(slots.count(i) for i in range(8)) for slots in it.combinations_with_replacement(range(j),s))
@lru_cache(None)
def successors(p,j,s):
    return tuple(d for d in distributions(j,s) if all(d[i]<=p[i] for i in range(j-1)))
@lru_cache(None)
def layer(j,a,b,c):
    # The state is the last two content-deficit vectors. Include even
    # unreachable states here; their path count starts at zero.
    old=[(Z,Z)] if j==1 else [(pp,p) for pp in distributions(j-2,a) for p in successors(pp,j-1,b)]
    new=[(p,d) for p in distributions(j-1,b) for d in successors(p,j,c)] if j<8 else [(Z,Z)]
    idx={v:i for i,v in enumerate(new)}
    edges=[]
    for src,(pp,p) in enumerate(old):
        for d in successors(p,j,c):
            req=[]
            if j>=2:
                # Column strictness: compare row j through letter k
                # with row j-1 through k-1. The last cutoff is output
                # dominance and is checked separately.
                lam=max(sum(p[:k])-sum(d[:k])-sum(pp[:k-1])+sum(p[:k-1]) for k in range(1,j))
                if lam>0: req.append((j-2,lam))
                req.extend((7+i,p[i]-d[i+1]) for i in range(j-1) if p[i]>d[i+1])
            assert all(1<=n<=max(a,b,c) for _,n in req)
            edges.append((src,idx[(p,d)] if j<8 else 0,tuple(req),d))
    return len(new),edges
def graph(d):
    ds=[0,0,0,*d,0]
    return [layer(j,*ds[j:j+3]) for j in range(1,9)]

def paths(stages,g,cap):
    dp=[[(Z,)]]
    for n,edges in stages:
        nxt=[[] for _ in range(n)]
        for a,b,needs,d in edges:
            if len(nxt[b])<cap and all(g[i]>=z for i,z in needs):
                nxt[b].extend(w+(d,) for w in dp[a][:cap-len(nxt[b])])
        dp=nxt
    return dp[0]

V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
D=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(v in ix for v in P):
            r=[0]*45
            for v,w in zip(P,(1,1,-1,-1)): r[ix[v]]=w
            D.append(r)
D=np.array(D,dtype=int)
def hives(ws,B):
    l,m,n=B; L=np.r_[0,l.cumsum()]; M=np.r_[0,m.cumsum()]
    hs=np.array([[L[j]+M[i]-sum(w[j][:i]) for i,j in V] for w in ws])
    if len(hs):
        assert np.min(hs@D.T)>=0 and len(set(map(tuple,hs)))==len(ws)
        for side,p in zip(([ix[0,j] for j in range(9)],[ix[j,8] for j in range(9)],
                           [ix[j,j] for j in range(9)]),B):
            assert np.all(np.diff(hs[:,side],axis=1)==p)
    return hs

def test(delta,bound=3,seconds=2.2):
    K=max(delta); STOP=bound+1; top=1+14*K; cnf=[[1]]
    stages=graph(delta)
    def bit(i,k):
        assert 1<=k<=K
        return 2+K*int(i)+int(k)-1
    def fresh():
        nonlocal top
        top+=1
        return top
    for i in range(14):
        for k in range(2,K+1): cnf.append([-bit(i,k),bit(i,k-1)])
    const=HD@delta
    BIG=32
    assert BIG>max(abs(const))+1 and BIG>2*K+2
    # A Horn row already violated at g=0 requires one positive input
    # in its support. Retain the inclusion-minimal clauses with row IDs.
    hit=[]; structural=[]; seen=set()
    for r in order[const[order]<1]:
        m=int(support[r])
        if m in seen: continue
        seen.add(m)
        if any(s&m==s for s in hit): continue
        hit.append(m); structural.append(int(r))
        cnf.append([bit(i,1) for i in cols[m]])
    dp=[[1]]; condvars={}
    def merge(a,b):
        if not a: return b
        if not b: return a
        q=[fresh() for _ in range(min(STOP,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(max(0,1-i),min(len(b),STOP-i)+1):
                cnf.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[q[i+j-1]])
        return q
    for n,edges in stages:
        ins=[[] for _ in range(n)]
        for a,b,needs,_ in edges:
            vals=dp[a]
            if not vals: continue
            if needs:
                cs=tuple(bit(i,k) for i,k in needs)
                if len(cs)>1:
                    if cs not in condvars:
                        f=fresh(); cnf.append([-x for x in cs]+[f]); condvars[cs]=f
                    cond=condvars[cs]
                else: cond=cs[0]
                vv=[]
                for x in vals:
                    if x==1: vv.append(cond)
                    else:
                        f=fresh(); cnf.append([-cond,-x,f]); vv.append(f)
                vals=vv
            ins[b].append(vals)
        dp=[]
        for xs in ins:
            while len(xs)>1:
                xs=[merge(xs[i],xs[i+1]) if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
            dp.append(xs[0] if xs else [])
    if len(dp[0])>=STOP: cnf.append([-dp[0][STOP-1]])
    cuts=[]; status="budget"; found=None
    end=min(start+259,time.monotonic()+seconds)
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as sat:
        def cut(c,witness):
            c=sorted(set(map(int,c))); cnf.append(c); sat.add_clause(c); cuts.append([c,witness])
        while time.monotonic()<end:
            sat.conf_budget(1800); ans=sat.solve_limited()
            if ans is None: continue
            if ans is False: status="UNSAT"; break
            md=set(sat.get_model())
            g=np.array([sum(bit(i,k) in md for k in range(1,K+1)) for i in range(14)])
            a=np.where(g==K,BIG,g)
            hv=HC@a+const
            bad=np.flatnonzero(hv<1)
            if len(bad):
                # If any coordinate reaches K it is represented by BIG;
                # no such coordinate can occur in a failing Horn row.
                # Select short clauses first. Coincident supports need
                # only one witness, even if many rows are violated.
                used=set(); added=0
                for r in sorted(bad,key=lambda r:int(support[r]).bit_count()):
                    m=int(support[r])
                    if m in used: continue
                    used.add(m)
                    jj=cols[m]; assert all(g[i]<K for i in jj)
                    cut([bit(i,g[i]+1) for i in jj],["horn",int(r),[int(g[i]) for i in jj]])
                    added+=1
                    if added==12: break
                continue
            B=boundary(a,delta); gaps=-np.diff(B,axis=1)
            if np.min(gaps)<0:
                for j in np.flatnonzero(gaps[2]<0):
                    assert g[j]<K and g[7+j]<K
                    cut([bit(j,g[j]+1),bit(7+j,g[7+j]+1)],["gap",int(j),int(g[j]),int(g[7+j])])
                continue
            eq=[[] for _ in range(3)]
            for k in range(3):
                for i in range(7):
                    ss=set()
                    for j in range(i,7):
                        if gaps[k,j]: break
                        jj=[7*k+j] if k<2 else [j,7+j]
                        assert all(g[z]<K for z in jj)
                        ss.update(bit(z,g[z]+1) for z in jj)
                        eq[k].append((tuple(sorted(ss)),(k,i,j)))
            if max(map(len,eq))>9 or sum(map(len,eq))>13:
                for es,n0 in [(x,10) for x in eq]+[(sum(eq,[]),14)]:
                    if len(es)>=n0:
                        keep=sorted(es,key=lambda x:(len(x[0]),x[1]))[:n0]
                        cut([v for vs,_ in keep for v in vs],["cost",[e for _,e in keep],g.tolist()])
                continue
            ws=paths(stages,g,STOP)
            assert len(ws)<=bound and np.min(H@B.ravel())>=1
            found=dict(B=B.tolist(),deficits=delta,g=a.tolist(),costs=list(map(len,eq)),count=len(ws),
                       h=hives(ws,B).tolist())
            status="survivor"; break
        lines=[s for s in sat.get_proof() or [] if s.strip() and not s.startswith("d")] if status=="UNSAT" else []
    checked=False
    if status=="UNSAT":
        if not lines or lines[-1].strip()!="0": lines.append("0")
        # Independent propagation-only check against the FINAL formula.
        # It is valid to include later, certified domain cuts from the start.
        checked=True
        with Solver(name="m22",bootstrap_with=cnf) as ck:
            for s in lines:
                z=list(map(int,s.split())); assert z.pop()==0
                if ck.propagate(assumptions=[-u for u in z])[0]:
                    checked=False; break
                ck.add_clause(z)
    tag="".join(map(str,delta))+"-le"+str(bound)
    rec=dict(delta=delta,bound=bound,initial_horn_rows=structural,cuts=cuts,clauses=len(cnf),
             status=status,checked=checked,survivor=found)
    if status=="UNSAT" and checked:
        raw=("\n".join(lines)+"\n").encode()
        rec["proof_sha256"]=hashlib.sha256(raw).hexdigest()
        # Save both objects, not a purported proof represented only by a hash.
        text="p cnf %d %d\n"%(top,len(cnf))+"".join(" ".join(map(str,c))+" 0\n" for c in cnf)
        (work/(tag+".cnf.gz")).write_bytes(gzip.compress(text.encode(),compresslevel=1,mtime=0))
        (work/(tag+".rup.gz")).write_bytes(gzip.compress(raw,compresslevel=1,mtime=0))
    return rec

# Give an explicit small representative of the previously attained
# sharp 12-hive shell, lowering its positive input gaps one at a time
# while retaining strictness and the cost bounds.
g=np.array([1,0,1,0,1,0,1,1,1,0,0,0,1,1])*2
ds=(1,)*7
def adm(a):
    B=boundary(a,ds); gap=-np.diff(B,axis=1)
    cost=[sum(1 for i in range(7) for j in range(i,7) if not any(row[i:j+1])) for row in gap]
    return np.min(H@B.ravel())>=1 and gap.min()>=0 and max(cost)<=9 and sum(cost)<=13
assert adm(g)
for i in np.flatnonzero(g):
    g[i]-=1
    if not adm(g): g[i]+=1
B=boundary(g,ds); ws=paths(graph(ds),g,65)
assert len(ws)==12
hh=hives(ws,B)
print("explicit 12-hive shell: partitions",B.tolist(),"minimum proper Horn slack",int((H@B.ravel()).min()),
      "all missing-letter masks",[sum((w[j][j-1]>0)<<(j-2) for j in range(2,8)) for w in ws],flush=True)

profiles=sorted({min(d,d[::-1]) for d in it.product((1,2,3),repeat=7)},
                key=lambda d:(d.count(3),sum(d),d))
results={}; solved=Counter(); checked=Counter(); survivor=None; slow=[]
with gzip.open(work/"audit.jsonl.gz","wt",compresslevel=1) as log:
    for idx,d in enumerate(profiles):
        if time.monotonic()>start+250: break
        rec=test(d)
        print(json.dumps(rec,separators=(",",":")),file=log)
        mult=1+(d!=d[::-1])
        results[d]=rec["status"]
        if rec["status"]=="UNSAT": solved[d.count(3)]+=mult
        else: slow.append(d)
        if rec["checked"]: checked[d.count(3)]+=mult
        if rec["survivor"]:
            survivor=rec["survivor"]; print("EXACT SURVIVOR",survivor,flush=True); break
        if idx%125==0:
            print("classes",idx+1,"ordered solved",sum(solved.values()),"RUP checked",sum(checked.values()),
                  "seconds",round(time.monotonic()-start,1),flush=True)
    # A sharp bound is not necessary for exclusion. If the box finishes
    # early, test globally for fibers of size four on the same box.
    extra=Counter(); extra_wit=None
    if len(results)==len(profiles) and not slow and time.monotonic()<start+190:
        for d in profiles:
            if time.monotonic()>start+250: break
            rec=test(d,4); print(json.dumps(rec,separators=(",",":")),file=log)
            if rec["checked"]: extra[d.count(3)]+=1+(d!=d[::-1])
            if rec["survivor"]:
                extra_wit=rec["survivor"]; break
        print("ordered profiles independently excluding count <=4",dict(extra),
              "four-hive witness",extra_wit,flush=True)
print("box [1,3]^7: ordered totals by number of 3s",
      sorted(Counter(d.count(3) for d in it.product((1,2,3),repeat=7)).items()),
      "excluded",sorted(solved.items()),"independent RUP",sorted(checked.items()),
      "attempted classes",len(results),"/",len(profiles),"inconclusive attempted classes",len(slow),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
