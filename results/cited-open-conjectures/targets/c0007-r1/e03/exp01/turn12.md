```python
from itertools import combinations as C
from collections import Counter
from hashlib import sha256
from pathlib import Path
from threading import Timer
from time import monotonic
import gzip, tempfile
from pysat.solvers import Glucose4, Minisat22

# A cut obstruction that does not assume anything about the suffix
# colouring. Test every canonical extension whose first 12 vertices
# are red-triangle-free, with all 13 suffix vertices otherwise free.
# For T = AP4 starts in the prefix, each suffix column sees <=1 member
# of T in blue. A red suffix triangle therefore leaves >=|T|-3 common
# red neighbours in T. These must be a blue clique, hence |T|<=8.
# A 13-vertex suffix must have a red triangle (91>84 degree argument).
# The inner-to-outer peeling bound gives e(prefix)<=29+|T|<=37.
# Turn 3 exhaustively classified the unique unordered 37-blue-edge
# prefix, and excluded every prefix with fewer blue edges.
redmask=int("14c73980e61ae0879",16)
P=tuple(C(range(12),2))
R=[0]*12
for k,(i,j) in enumerate(P):
    if redmask>>k&1:
        R[i]|=1<<j
        R[j]|=1<<i
tw=[sum(1<<j for j in range(i) if not ((R[i]^R[j])&~((1<<i)|(1<<j))))
    for i in range(12)]
cores=set()
def orders(order,rem,pred,S,T):
    if not rem:
        cores.add(sum(1<<k for k,(i,j) in enumerate(P)
                      if not (R[order[i]]>>order[j])&1))
        return
    q=rem
    while q:
        bit=q&-q; q-=bit
        v=bit.bit_length()-1
        if tw[v]&rem: continue
        b=pred[v]
        if (b&(b-1))&T: continue
        h=(S&b).bit_length()
        nt=T|(b&((1<<(h-1))-1)) if h else T
        p=pred.copy()
        q1=(rem^bit)&~R[v]
        while q1:
            w=q1&-q1; q1-=w
            p[w.bit_length()-1]|=1<<len(order)
        orders(order+(v,),rem^bit,p,S|b,nt)
orders((),4095,[0]*12,0,0)
assert len(cores)==30
print("complete ordered 37-edge prefix catalogue:",len(cores),flush=True)

def starts(B):
    return sum(1<<i for i in range(12) if any(
        {(i,e),(c,e),(c,d)}<=B for c,d,e in C(range(i+1,12),3)))

# Check whether ANY red triangle can be appended on the right, with
# arbitrary blue cross-neighbourhoods. Every actual suffix triangle
# restricts to such an extension. No assumption on its three gaps.
def triangle_projection(mask):
    B={p for k,p in enumerate(P) if mask>>k&1}
    T=starts(B)
    counts=Counter()
    if T.bit_count()!=8:
        return T,[],counts
    covers={T^sum(1<<v for v in s) for s in C(range(12),5)
            if all(T>>v&1 for v in s) and all(p in B for p in C(s,2))}
    if not covers: return T,[],counts
    clique=[True]*4096
    for m in range(1,4096):
        b=m&-m; i=b.bit_length()-1; q=m^b
        clique[m]=clique[q] and all((i,j) in B for j in range(i+1,12) if q>>j&1)

    def advance(b,S,T):
        if (b&(b-1))&T: return None
        h=(b&S).bit_length()
        return S|b,(T|(b&((1<<(h-1))-1))) if h else T
    S=sum(1<<i for i,j in B) if False else sum(
        1<<i for i in range(12) if any((i,j) in B for j in range(i+1,12)))
    cols=[m for m in range(4096) if m.bit_count()<=5 and
          m&T and advance(m,S,T) is not None]
    by={1<<i:[m for m in cols if (m&T)==1<<i] for i in range(12) if T>>i&1}
    sig=set()
    for x in cols:
        sx,tx=advance(x,S,T)
        for y in cols:
            if x&y&T: continue
            t2=advance(y,sx,tx)
            if t2 is None: continue
            for cover in covers:
                labels=(x|y)&T
                if cover&labels!=labels: continue
                for z in by[cover^labels]:
                    if not clique[4095^(x|y|z)]: continue
                    if advance(z,*t2) is None: continue
                    sig.add((x&T,y&T,z&T))
                    counts["ordered cross-mask triples"]+=1
    return T,sorted(sig),counts

live={}
hist=Counter()
for m in sorted(cores):
    T,sig,c=triangle_projection(m)
    hist[T.bit_count(),bool(sig)]+=1
    if sig: live[m]=(T,sig,c)
print("prefixes by (#AP4 starts, appendable red triangle)",dict(hist),flush=True)
print("surviving prefix masks (blue), ordered triangle label triples, exact cross templates:",
      [(hex(m),len(s),c["ordered cross-mask triples"]) for m,(t,s,c) in live.items()],
      flush=True)

# For each surviving template encode the unrestricted 13-vertex suffix
# and all free cross edges, with both endpoints canonically reconstructed.
# Require some red suffix triangle, and on every red triangle impose its
# exact projected label-triple table via binary incompatibilities and
# the possible third labels. Prefixes ruled out above need no solver.
V=tuple(range(1,26)); I=tuple(range(2,25)); H=tuple(range(13,26))
out=Path(tempfile.mkdtemp(prefix="ap6-prefix12-"))
start=monotonic()
def neg(x): return not x if type(x) is bool else -x
class CNF:
    def __init__(self): self.n=0; self.cl=[]
    def var(self): self.n+=1; return self.n
    def add(self,*xs):
        s=set()
        for x in xs:
            if type(x) is bool:
                if x: return
            elif -x in s: return
            else: s.add(x)
        self.cl.append(sorted(s,key=lambda x:(abs(x),x)))
    def either(self,x,y):
        if type(x) is bool: return True if x else y
        if type(y) is bool: return True if y else x
        if x==y: return x
        if x==-y: return True
        z=self.var()
        self.add(-x,z);self.add(-y,z);self.add(x,y,-z)
        return z
    def both(self,x,y): return neg(self.either(neg(x),neg(y)))

def formula(m,T,sig):
    f=CNF()
    fixed={(i+1,j+1):bool(m>>k&1) for k,(i,j) in enumerate(P)}
    B={p:fixed[p] if p in fixed else f.var() for p in C(I,2)}
    s2=dict.fromkeys(I,False);s4=dict.fromkeys(I,False)
    for j in I:
        short=long=False
        for i in reversed(range(2,j)):
            v=B[i,j]
            f.add(neg(v),neg(long))
            q=f.both(v,s2[i]);r=f.both(v,s4[i]);w=f.both(v,short)
            s2[i]=f.either(s2[i],v);s4[i]=f.either(s4[i],w)
            short=f.either(short,q);long=f.either(long,r)
        B[1,j]=neg(long)
        if j<=12: f.add(B[1,j] if fixed[1,j] else neg(B[1,j]))
    le={0:False,24:True}
    for j in range(1,24): le[j]=f.var()
    for j in range(1,25): f.add(neg(le[j-1]),le[j])
    B[1,25]=le[1]
    for j in I: B[j,25]=f.both(le[j],f.either(neg(le[j-1]),neg(s4[j])))
    for s in C(V,5): f.add(*(B[p] for p in C(s,2)))
    tri=[]
    labels=[1<<i for i in range(12) if T>>i&1]
    row=lambda bit:bit.bit_length()
    domains=[sorted({ss[i] for ss in sig}) for i in range(3)]
    nxt={(x,y):sorted({z for a,b,z in sig if a==x and b==y})
         for x in domains[0] for y in domains[1]}
    for j in H:
        for x,y in C(labels,2): f.add(neg(B[row(x),j]),neg(B[row(y),j]))
    for i,j,k in C(H,3):
        t=f.both(neg(B[i,j]),f.both(neg(B[i,k]),neg(B[j,k])))
        tri.append(t)
        for v,ds in zip((i,j,k),domains):
            f.add(neg(t),*(B[row(x),v] for x in ds))
        for (x,y),zs in nxt.items():
            f.add(neg(t),neg(B[row(x),i]),neg(B[row(y),j]),*(B[row(z),k] for z in zs))
    f.add(*tri)
    return f,B

def check(cl,pr,deadline):
    with Minisat22() as s:
        dead=False
        for c in cl:
            if not s.add_clause(c,no_return=False):
                dead=True;break
        for step,line in enumerate(pr,1):
            if step%2048==0 and monotonic()>deadline: return "check timeout"
            w=line.split()
            if not w or w[0]=="d": continue
            assert w[-1]=="0"
            c=list(map(int,w[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:
                return "not RUP"
            if not c: return "checked"
            if not dead: dead=not s.add_clause(c,no_return=False)
    return "no empty clause"

results=Counter()
for idx,(m,(T,sig,_)) in enumerate(sorted(live.items(),key=lambda z:len(z[1][1]))):
    left=210-(monotonic()-start)
    if left<2: break
    f,B=formula(m,T,sig)
    with Glucose4(bootstrap_with=f.cl,with_proof=True) as g:
        ti=Timer(max(.5,min(38,left/(len(live)-idx)*.65)),g.interrupt)
        ti.start()
        try: ans=g.solve_limited(expect_interrupt=True)
        finally: ti.cancel();ti.join()
        if ans is True:
            pos={x for x in g.get_model() if x>0}
            ev=lambda x:x if type(x) is bool else (abs(x) in pos)==(x>0)
            blue={p for p,v in B.items() if ev(v)}
            K=sum(all(p not in blue for p in C(s,2)) for s in C(V,5))
            A=sum({(x,f),(b,f),(b,e),(c,e),(c,d)}<=blue for x,b,c,d,e,f in C(V,6))
            mask=hex(sum(1<<k for k,p in enumerate(C(V,2)) if p not in blue))
            print("full SAT certificate: prefix",hex(m),"red K5 / 53130",K,
                  "blue AP6 / 177100",A,"red mask",mask,flush=True)
            assert K==A==0
            results["witness"]+=1
            break
        if ans is None:
            results["unknown"]+=1
            continue
        pr=g.get_proof()
    data=("\n".join(pr)+"\n").encode()
    tag=hex(m)[2:]
    with gzip.open(out/(tag+".rup.gz"),"wb",compresslevel=1) as w: w.write(data)
    with gzip.open(out/(tag+".cnf.gz"),"wt",compresslevel=1) as w:
        w.write(f"p cnf {f.n} {len(f.cl)}\n")
        for c in f.cl:w.write(" ".join(map(str,c))+" 0\n")
    state=check(f.cl,pr,min(start+231,monotonic()+15))
    results[state]+=1
    print("prefix proof",hex(m),state,"lines",len(pr),"sha256",
          sha256(data).hexdigest(),flush=True)
print("all endpoint choices, red-triangle-free 12-prefix: structurally excluded",
      30-len(live),"suffix CNFs",dict(results),"unstarted",len(live)-sum(results.values()),
      flush=True)
```
