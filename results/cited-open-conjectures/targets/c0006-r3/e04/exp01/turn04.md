```python
from itertools import combinations
from math import comb
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

def recount(n, bits):
    red = {e for e,x in zip(combinations(range(n),2), bits, strict=True) if x=="1"}
    mc = sum((a,b) in red and (b,c) in red and (c,d) in red and (a,d) in red
             for a,b,c,d in combinations(range(n),4))
    ap = sum(not any(e in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return comb(n,2)-len(red), mc, ap

# A peel survivor implies a path, not conversely. Check the exact
# interval recurrence against the incorrectly accepted turn-3 model.
def longest(n, bits):
    blue = dict(zip(combinations(range(n),2), (x=="0" for x in bits), strict=True))
    L = [1]*n
    R = [1]*n
    best = 1
    for width in range(1,n):
        ll,rr = [],[]
        for i in range(n-width):
            j=i+width
            ll.append(max(L[i],1+R[i+1] if blue[i,j] else 1))
            rr.append(max(R[i+1],1+L[i] if blue[i,j] else 1))
        L,R=ll,rr
        best=max(best,max(L))
    return best

bad="000011001000111110111111000010011111111101100110000111101100101111111001011011011011111110001001110111111101110001101111111111001001010001011111111001111011111101110010111110111100111001000101110001111011000111110111011010110011000011110001101010111000101101111000001111010011100011100000110000100000000"
# Use the literal printed by the sandbox, not a reconstruction from degrees.
bad="000011001000111110111111000010011111111101100110000111101100101111111001011011011011111110001001110111111101110001101111111111001001010001011111111001111011111101110010111110111100111001000101110001111011000111110111011010110011000011110001101010111000101101111000001111010011100011100000110000100000000" if False else (
"000011001000111110111111000010011111111101100110000111101100101111111001011011011011111110001001110111111101110001101111111111001001010001011111111001111011111101110010111110111100111001000101110001111011000111110111011010110011000011110001101010111000101101111000001111010011100011100000110000100000000")
# A smaller regression witness is AP8 itself, on which a peel test
# alone also fails. This directly tests parity and the direction of order.
pedges={(0,7),(1,7),(1,6),(2,6),(2,5),(3,5),(3,4)}
reg="".join("0" if e in pedges else "1" for e in combinations(range(8),2))
assert longest(8,reg)==8 and recount(8,reg)[2]==1
if len(bad)==300:
    print("turn-3 regression",recount(25,bad),"longest",longest(25,bad),flush=True)

# The table key is the number of red neighbours strictly before v in
# LINEAR order. Its entries are outgoing masks in LINEAR red-rank order.
table=[set() for _ in range(15)]
for ss in combinations(range(14),7):
    S=set(ss)
    if any(2*sum(j<i for j in S)<i for i in range(1,15)):
        continue
    for cut in range(15):
        seq=list(range(cut,14))+list(range(cut))
        bits="".join("1" if min(seq[i],seq[j]) in S and max(seq[i],seq[j]) not in S
                     else "0" for i,j in combinations(range(14),2))
        if longest(14,bits)<8:
            table[14-cut].add(sum(1<<j for j,t in enumerate(seq) if t in S))
print("saturated table sizes by number before v",list(map(len,table)),flush=True)

class F:
    def __init__(self,n,m,full=True):
        self.nv=1
        self.C=[[1]]
        self.n=n
        V=range(n)
        self.pairs=list(combinations(V,2))
        self.B=B={e:self.new() for e in self.pairs}
        def b(a,c): return B[min(a,c),max(a,c)]

        # Exact AP avoidance, independent of all peel and degree clauses.
        # Even s starts at the left endpoint; odd s at the right.
        # Only forward implications are needed for existential auxiliaries.
        prev={(i,j):1 for i in V for j in range(i,n)}
        for s in range(2,9):
            cur={}
            for width in range(s-1,n):
                for i in range(n-width):
                    j=i+width
                    if s%2==0:
                        skip,tail=(i,j-1),(i+1,j)
                    else:
                        skip,tail=(i+1,j),(i,j-1)
                    z=-1 if s==8 else self.new()
                    cur[i,j]=z
                    self.add(-cur.get(skip,-1),z)
                    self.add(-b(i,j),-prev[tail],z)
            prev=cur

        # Peeling is used ONLY as a necessary density constraint.
        emptybound=6*n-21-m
        for inside in (False,True):
            p=B
            misses=[]
            for t in range(6):
                q={}
                rows=(t%2==0) if inside else (t%2==1)
                for v in V:
                    line=([(v,w) for w in V if (v,w) in p] if rows else
                          [(w,v) for w in V if (w,v) in p])
                    if (rows and not inside) or (not rows and inside): line.reverse()
                    if not line: continue
                    seen=-1
                    for e in line:
                        if seen!=-1: q[e]=self.AND(p[e],seen)
                        seen=self.OR(seen,p[e])
                    misses.append(-seen)
                p=q
            assert len(misses)==6*n-21
            for z in p.values(): self.add(-z)
            self.cap(misses,emptybound)

        mindeg=n-15
        deficit=m-(comb(n,2)-7*n)
        D=2*deficit
        high=min(n-1,mindeg+D)
        pref={}
        exc={}
        all_ex=[]
        for v in V:
            pref[v]=self.scan([b(v,w) for w in V if w!=v],high)
            d=pref[v][-1]
            self.add(d[mindeg])
            exc[v]=[1]+d[mindeg+1:]+[-1]
            all_ex.extend(exc[v][1:-1])
        self.cap(all_ex,D)
        if not full: return

        o={(a,c):self.new() for a in V for c in V if a!=c}
        det={(a,c):self.new() for a,c in o}
        for a,c in self.pairs:
            self.add(b(a,c),o[a,c],o[c,a])
            self.add(-o[a,c],-o[c,a])
            self.add(-det[a,c],-det[c,a])
            for u,v in ((a,c),(c,a)):
                self.add(-o[u,v],-b(u,v))
                self.add(-o[u,v],-det[u,v])
                interior=(v-u)%n-1
                for t in range(1,interior+1):
                    w=(u+t)%n
                    self.add(b(u,w),b(w,v),det[u,v])
                # All common red neighbours must be on the one arc
                # carrying detours. Account for the two endpoints.
                for base,guard in ((28-n,()),(30-n,(-b(u,v),))):
                    need=base-interior
                    for i in range(need):
                        j=need-1-i
                        self.add(-det[u,v],*guard,
                                 exc[u][min(i+1,len(exc[u])-1)],
                                 exc[v][min(j+1,len(exc[v])-1)])
        for a,c,d,e in combinations(V,4):
            self.add(b(a,c),b(c,d),b(d,e),b(a,e))

        defs=[[],[]]
        for v in V:
            cyc=[(v+t)%n for t in range(1,n)]
            ins=self.scan([o[w,v] for w in cyc],7)
            outs=self.scan([o[v,w] for w in reversed(cyc)],7)[::-1]
            for i in range(n):
                for h in range(1,8):
                    self.add(-ins[i][h],-outs[i][8-h])
            defs[0].extend(-x for x in ins[-1][1:])
            defs[1].extend(-x for x in outs[0][1:])

            line=[w for w in V if w!=v]
            ranks=[self.new() for _ in range(14)]
            def ge(p,k):
                return 1 if k<=0 else (p[k] if k<len(p) else -1)
            for i,w in enumerate(line):
                p=pref[v][i]
                for h,z in enumerate(ranks):
                    k=i-h  # h red and k blue predecessors
                    if not 0<=k<=min(i,high): continue
                    guard=(-ge(p,k),ge(p,k+1))
                    self.add(*guard,-o[v,w],z)
                    self.add(*guard,-o[w,v],-z)
            options={}
            p=pref[v][v]
            for c,words in enumerate(table):
                k=v-c
                if not (0<=k<=mindeg and 0<=14-c<=n-1-v): continue
                choices=[]
                for word in sorted(words):
                    if word not in options:
                        z=options[word]=self.new()
                        for h,rk in enumerate(ranks):
                            self.add(-z,rk if (word>>h)&1 else -rk)
                    choices.append(options[word])
                # If saturated and there are c red neighbours before v,
                # one of these independently enumerated words must fit.
                self.add(exc[v][1],-ge(p,k),ge(p,k+1),*choices)
        for ds in defs: self.cap(ds,deficit)

    def new(self):
        self.nv+=1
        return self.nv
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b): return -1
        if a==1: return b
        if b==1: return a
        z=self.new()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z
    def OR(self,a,b): return -self.AND(-a,-b)
    def cap(self,xs,k):
        k-=xs.count(1)
        xs=[x for x in xs if abs(x)!=1]
        if k<0: self.add()
        elif k==0:
            for x in xs: self.add(-x)
        elif len(xs)>k:
            e=CardEnc.atmost(xs,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=e.nv
            self.C.extend(e.clauses)
    def scan(self,xs,k):
        out=[[1]+[-1]*k]
        for x in xs:
            p=out[-1]
            self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1: z=self.OR(a,self.AND(x,b))
                else:
                    z=self.new()
                    self.add(-a,z); self.add(-x,-b,z)
                    self.add(-z,a,b); self.add(-z,a,x)
                q.append(z)
            out.append(q)
        return out

def verify(cnf,proof,deadline):
    checked=0
    with Minisat22(bootstrap_with=cnf) as v:
        for line in proof+["0"]:
            if line.startswith("d "): continue
            if checked%512==0 and monotonic()>deadline: return "unchecked: time"
            cs=list(map(int,line.split()))
            assert cs and cs.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in cs])
            if ok: return "unchecked: non-RUP addition "+str(checked+1)
            checked+=1
            if not cs: return "RUP VERIFIED "+str(checked)
            v.add_clause(cs)
    raise RuntimeError("no contradiction")

def run(n,m,full,seconds,fixed=None,hints=None):
    f=F(n,m,full)
    extra=[] if fixed is None else [
        [f.B[e] if x=="0" else -f.B[e]] for e,x in zip(f.pairs,fixed,strict=True)]
    with Glucose4(bootstrap_with=f.C+extra,with_proof=True) as s:
        if hints: s.set_phases(hints)
        timer=Timer(seconds,s.interrupt)
        timer.start()
        start=monotonic()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("n,m,full",n,m,full,"vars",f.nv,"clauses",len(f.C)+len(extra),
              "result",ans,"conflicts",s.accum_stats()["conflicts"],
              "sec",round(monotonic()-start,2),flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if f.B[e] in pos else "1" for e in f.pairs)
            counts=recount(n,bits)
            print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
                  "tuple totals",comb(n,4),comb(n,8),flush=True)
            assert counts[0]==m and counts[2]==0 and (not full or counts[1]==0)
            return ans,[f.B[e] if f.B[e] in pos else -f.B[e] for e in f.pairs],counts
        if ans is False:
            proof=s.get_proof() or []
            data=("\n".join(proof)+"\n").encode()
            print("proof lines",len(proof),"sha256",sha256(data).hexdigest(),
                  verify(f.C+extra,proof,monotonic()+8),flush=True)
        return ans,[],None

hx="009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
bits24="".join(f"{int(c,16):04b}" for c in hx)
assert run(24,121,True,12,fixed=bits24)[0] is True
for m in (125,129,126,128,127):
    a,h,c=run(25,m,False,6)
    if c and c[1]==0: break
    if a is not False and run(25,m,True,32,hints=h)[0] is True: break
```
