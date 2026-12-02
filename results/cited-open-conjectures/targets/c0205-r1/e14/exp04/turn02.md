```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

t0 = monotonic()
deadline = t0 + 278
V = tuple(range(15))
A, B = V[:7], V[7:]
cross = {(i,7+i) for i in range(3)} | {(10,3),(10,4),(11,5),(12,6)}
E = [(u,v) for P in (A,B) for u in P for v in P if u != v]
J = {e:i for i,e in enumerate(E)}
ALL = (1<<98)-1
am = (1<<42)-1
bm = ALL ^ am
T = 99
O = [100+i for i in V]
I = [115+i for i in V]
assert len(E) == 98

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def states(P):
    ao = {u:sum(1<<v for x,v in cross if x==u) for u in P}
    ai = {v:sum(1<<u for u,y in cross if y==v) for v in P}
    whole = sum(1<<u for u in P)
    ans = [[] for _ in range(3)]
    for s in range(3):
        for S in combinations(P,s):
            live = whole ^ sum(1<<u for u in S)
            l = live
            while True:
                r = live ^ l
                ls,rs = tuple(bits(l)),tuple(bits(r))
                p=q=m=0
                for u in ls: p |= ao[u]
                for v in rs: q |= ai[v]
                out = {u:len(P)-1+ao[u].bit_count()-(len(rs) if l>>u&1 else 0) for u in P}
                if 10 in P: out[10] = min(3,out[10])
                ind = {u:len(P)-1+ai[u].bit_count()-(len(ls) if r>>u&1 else 0) for u in P}
                bad = sum(1<<u for u in P if min(out[u],ind[u])<3 or max(out[u],ind[u])<4)
                cand=[]
                for u in ls:
                    for v in rs:
                        j=J[u,v]
                        m |= 1<<j
                        if u!=10 and min(out[u],ind[u],out[v],ind[v])>=3 and not bad & ~((1<<u)|(1<<v)):
                            cand.append(j)
                if not bad or cand: ans[s].append((l,r,p,q,m,not bad,tuple(cand)))
                if not l: break
                l = (l-1)&live
    return ans

sa,sb = states(A),states(B)
sc = set()
for s in range(3):
    for l,r,p,q,m,ok,_ in sa[s]:
        if not ok: continue
        for ll,rr,_,__,n,ok2,___ in sb[2-s]:
            if ok2 and (l|ll) and (r|rr) and not (p&rr or q&ll):
                sc.add(m|n)
assert 0 not in sc

def antichain(ms):
    ordered = sorted(set(ms),key=lambda m:(m.bit_count(),m))
    if not ordered: return ()
    if ordered[0]==0: return (0,)
    if len(ordered)<120:
        out=[]
        for m in ordered:
            if not any(n&m==n for n in out): out.append(m)
        return tuple(out)
    out=[]
    inc=[0]*98
    for m in ordered:
        c=(1<<len(out))-1
        for j in bits(ALL^m):
            c &= ~inc[j]
            if not c: break
        if c: continue
        bit=1<<len(out)
        for j in bits(m): inc[j] |= bit
        out.append(m)
    return tuple(out)

cuts=antichain(sc)
inc=[0]*98
for k,m in enumerate(cuts):
    for j in bits(m): inc[j] |= 1<<k

@lru_cache(None)
def cut_candidates(blockmask,missing):
    c=(1<<len(cuts))-1
    for i in bits(blockmask ^ missing):
        c &= ~inc[i]
        if not c: break
    return c

# opts[j][m] contains remote missing masks compatible with local missing
# mask m when arc j survives. Reject a pair if it erases an entire SC cut.
opts=[{} for _ in E]
for loc,other,lmask,rmask in ((sa,sb,am,bm),(sb,sa,bm,am)):
    for s in range(3):
        otherstates=[v for v in other[2-s] if v[5]]
        for l,r,p,q,m,ok,es in loc[s]:
            if not es: continue
            ext={n for ll,rr,_,__,n,___,____ in otherstates if not (p&rr or q&ll)}
            if not ext: continue
            for j in es:
                lm=m^(1<<j)
                c=cut_candidates(lmask,lm)
                ns={n for n in ext if not c & cut_candidates(rmask,n)}
                if ns: opts[j].setdefault(lm,set()).update(ns)
for d in opts:
    for m in d: d[m]=antichain(d[m])
print("SC cuts",len(sc),"inclusion-minimal",len(cuts),
      "local witness masks",sum(map(len,opts)),"setup seconds",round(monotonic()-t0,2),flush=True)

class Formula:
    def __init__(self):
        self.cnf=[[T]]
        self.top=129
        self.memo={}
        self.abs={}
    def OR(self,xs):
        s=set(xs)
        if T in s or any(-x in s for x in s): return T
        s.discard(-T)
        if not s: return -T
        if len(s)==1: return s.pop()
        key=tuple(sorted(s))
        if key not in self.memo:
            self.top+=1
            y=self.top
            self.memo[key]=y
            self.cnf.append([-y,*key])
            self.cnf.extend([y,-x] for x in key)
        return self.memo[key]
    def AND(self,xs):
        return -self.OR(-x for x in xs)
    def absent(self,m):
        if m not in self.abs: self.abs[m]=self.AND(-j-1 for j in bits(m))
        return self.abs[m]

def build(P):
    full=len(P)==15
    f=Formula()
    blockmask = ALL if full else am if P==A else bm
    for u in P:
        f.cnf.append([O[u],I[u]])
        for i,flag in ((0,O[u]),(1,I[u])):
            d=sum(e[i]==u for e in cross)
            xs=[j+1 for j,e in enumerate(E) if e[i]==u]
            for c in combinations(xs,len(xs)-3+d+1): f.cnf.append(list(c))
            for c in combinations(xs,len(xs)-4+d+1): f.cnf.append([-flag,*c])
            for c in combinations(xs,4-d): f.cnf.append([flag,*(-x for x in c)])
    if 10 in P: f.cnf.append([-O[10]])
    for m in cuts:
        if m & ~blockmask == 0: f.cnf.append([j+1 for j in bits(m)])
    for a,b in [((0,7),(1,8)),((1,8),(2,9)),((3,),(4,)),
                ((5,11),(6,12)),((13,),(14,))]:
        a=tuple(z for u in a if u in P for z in (O[u],I[u]))
        b=tuple(z for u in b if u in P for z in (O[u],I[u]))
        for z in product((0,1),repeat=2*len(a)):
            if z[:len(a)]>z[len(a):]:
                f.cnf.append([-x if c else x for x,c in zip(a+b,z)])
    for j in bits(blockmask):
        u,v=E[j]
        if full:
            w=f.OR(f.AND((f.absent(m),f.OR(f.absent(n) for n in ns)))
                   for m,ns in sorted(opts[j].items()))
        else:
            w=f.OR(f.absent(m) for m in antichain(opts[j]))
        f.cnf.append([-j-1,-O[u],-I[v],w])
    return f

def check_rows(rows):
    ds=[sum(1<<u for u in S) for d in range(3) for S in combinations(V,d)]
    def failures(rows):
        pred=[sum(1<<u for u in V if rows[u]>>v&1) for v in V]
        def reach(seed,live,rs):
            seen=front=seed
            while front:
                m=0
                for u in bits(front): m |= rs[u]
                front=m & live & ~seen
                seen |= front
            return seen
        @lru_cache(None)
        def parts(live):
            todo=live
            ps=[]
            while todo:
                seed=todo&-todo
                C=reach(seed,live,rows)&reach(seed,live,pred)
                m=n=0
                for u in bits(C):
                    m |= rows[u]
                    n |= pred[u]
                ps.append((C,m,n))
                todo ^= C
            return ps
        fail=[]
        for S in ds:
            ps=parts(127&~S)+parts(32640&~S)
            for direction in (1,2):
                reached=ps[0][0]
                while True:
                    m=0
                    for part in ps:
                        if reached&part[0]: m |= part[direction]
                    nxt=reached
                    for C,_,__ in ps:
                        if C&m: nxt |= C
                    if nxt==reached: break
                    reached=nxt
                if reached != 32767^S:
                    fail.append(tuple(bits(S)))
                    break
        return fail
    ind=[sum(row>>v&1 for row in rows) for v in V]
    out=[row.bit_count() for row in rows]
    print("rows",rows,"indegrees",ind,"outdegrees",out,"SC failures",failures(rows),flush=True)
    assert all(min(i,o)>=3 and max(i,o)>=4 for i,o in zip(ind,out))
    assert not failures(rows)
    cert={}
    for u in V:
        for v in bits(rows[u]):
            r=rows.copy()
            r[u]^=1<<v
            fails=failures(r)
            assert fails,(u,v,"removable")
            cert[u,v]=fails[0]
    print("all-arc separators",cert,flush=True)

def hashcnf(cnf):
    h=sha256()
    for c in cnf: h.update((' '.join(map(str,c))+' 0\n').encode())
    return h.hexdigest()

def verify(cnf,proof):
    adds=0
    with Solver(name='m22',bootstrap_with=cnf) as v:
        for line in proof:
            if line.startswith('d'): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c])
            if ok: return ("non-RUP",adds,c[:12])
            adds+=1
            if not c: return ("verified empty clause",adds)
            v.add_clause(c)
            if adds%2048==0 and monotonic()>deadline+10:
                return ("partial RUP check",adds)
    return ("no empty clause",adds)

for tag,P,budget in (("A projection",A,26),("B projection",B,26),("joint",V,220)):
    f=build(P)
    digest=hashcnf(f.cnf)
    print(tag,"vars",f.top,"clauses",len(f.cnf),"sha256",digest,flush=True)
    seconds=min(budget,deadline-monotonic()-10)
    if seconds<=0: break
    with Solver(name='g4',bootstrap_with=f.cnf,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.daemon=True
        timer.start()
        try: res=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        print(tag,res,"conflicts",s.accum_stats()['conflicts'],
              "seconds",round(monotonic()-t0,2),flush=True)
        if res is False:
            proof=s.get_proof()
            print("proof lines",len(proof),"sha256",
                  sha256(('\n'.join(proof)+'\n').encode()).hexdigest(),flush=True)
            print("independent RUP check",verify(f.cnf,proof),flush=True)
            print("excluded fork for every heavy-arc count and degree profile",flush=True)
            break
        if res:
            pos={x for x in s.get_model() if x>0}
            rows=[sum(1<<v for v in V if (u,v) in cross or
                      ((u,v) in J and J[u,v]+1 in pos)) for u in V]
            if P==V: check_rows(rows)
            else: print("projected interior rows",
                        [rows[u] & sum(1<<v for v in P) for u in P],flush=True)
```
