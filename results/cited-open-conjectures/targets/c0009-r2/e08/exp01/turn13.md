```python
import sys, subprocess, tempfile, time
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-merge-", dir=".")).resolve()
p = w/"replay.py"
p.write_text(r'''
import sys, time, gzip, hashlib, shutil
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

W = Path(__file__).resolve().parent
mode, ws, us = sys.argv[1:]
word,u = int(ws,16),int(us)
n = 27 if mode=="control" else 28
rows = [int(x,16) for x in """550007e 27fc 5500078 27f0 27e0 5500040 5500000
ef00 ee00 fc00 3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000
2a80000 2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0""".split()]
if mode=="control":
    def red(i,j): return (rows[min(i,j)]>>max(i,j))&1
    H = next(h for h in range(n) if sum(not red(h,j) for j in range(n) if j!=h)==16)
    core = sorted([H]+[j for j in range(n) if j!=H and not red(j,H)])
    X = [j for j in range(n) if j not in core]
    absolute = core+X
    u = core.index(H)
    scan = core[u+1:]+core[:u]
    word = next(v for v in range(65536) if v.bit_count()==8 and
                all(red(a,b) or ((v>>i)&1 and not (v>>j)&1)
                    for i,a in enumerate(scan) for j,b in enumerate(scan) if i<j))

# Stable labels: core vertices 0..16 are sorted and include hub u.
# Labels 17..n-1 are the sorted nonneighbors. Only the merge of the
# two sorted lists is unknown. A single SAT instance covers all merges.
E={ij:i for i,ij in enumerate(combinations(range(n),2),1)}
F=[]; top=len(E)
def edge(a,b): return E[min(a,b),max(a,b)]
def var():
    global top
    top+=1
    return top
def neg(x): return not x if type(x) is bool else -x
def add(*xs):
    if any(x is True for x in xs): return
    c=list(dict.fromkeys(x for x in xs if x is not False))
    if not any(-x in c for x in c): F.append(c)
def equiv_and(q,a,b):
    add(neg(q),a); add(neg(q),b); add(neg(a),neg(b),q)

scan=[(u+1+k)%17 for k in range(16)]
forced={}
for y in scan: forced[edge(y,u)]=True
for x in range(17,n): forced[edge(x,u)]=False
for i,a in enumerate(scan):
    for j in range(i+1,16):
        if not ((word>>i)&1) or ((word>>j)&1):
            forced[edge(a,scan[j])]=False
for e,val in sorted(forced.items()): add(e if val else -e)
def blue(a,b):
    e=edge(a,b)
    return forced.get(e,e)

# Gap <= j means x appears before core vertex j.
G={(x,j):var() for x in range(17,n) for j in range(17)}
for x in range(17,n):
    for j in range(17):
        if j: add(-G[x,j-1],G[x,j])
        if x>17: add(-G[x,j],G[x-1,j])
def before(a,b):
    if a<17<=b: return -G[b,a]
    if b<17<=a: return G[a,b]
    return a<b

# Prune single-X gap/side choices by exact unit propagation on K18.
def probe(gap,side):
    N=18
    sh=lambda a:a+(a>=gap)
    h=sh(u)
    r=[0]*N; b=[0]*N
    def mark(rows,i,j): rows[i]|=1<<j; rows[j]|=1<<i
    for (i,j),e in E.items():
        if j<17 and e in forced: mark(b if forced[e] else r,sh(i),sh(j))
    mark(r,h,gap)
    for y in scan:
        j=sh(y)
        if (min(h,gap)<j<max(h,gap))!=side: mark(r,gap,j)
    def too_long(extra=None):
        L=[1]*N; R=[1]*N
        for d in range(1,N):
            for i in range(N-d):
                j=i+d; a=L[i+1]; c=R[i]
                if ((r[i]>>j)&1) or (i,j)==extra: a,c=max(a,c+1),max(c,a+1)
                if max(a,c)>8: return True
                L[i]=a;R[i]=c
        return False
    while True:
        if too_long(): return False
        for i,j in combinations(range(N),2):
            if not (((r[i]|b[i])>>j)&1) and too_long((i,j)): mark(b,i,j)
        old=r[:]
        for i,j in combinations(range(N),2):
            c=b[i]&b[j]
            if not c: continue
            inside=(1<<j)-(1<<(i+1))
            if c&inside and c&~inside: return False
            opp=~inside if c&inside else inside
            for a,z in ((i,b[j]&opp&~(1<<i)),(j,b[i]&opp&~(1<<j))):
                while z:
                    lb=z&-z; mark(r,a,lb.bit_length()-1); z-=lb
        if any(a&b0 for a,b0 in zip(r,b)): return False
        if r==old: return True

slots=[(g,s) for g in range(18) for s in (False,True) if probe(g,s)]
for x in range(17,n):
    choices=[]
    for gap,side in slots:
        t=var(); choices.append(t)
        if gap: add(-t,-G[x,gap-1])
        if gap<17: add(-t,G[x,gap])
        for y in scan:
            inside=(gap<=y<u) if gap<=u else (u<y<gap)
            if inside!=side: add(-t,-edge(x,y))
    add(*choices)

# Consecutive inward edges i->j->k extend precisely when k lies between
# i and j. A directed red-edge rank counts edges; its maximum is seven.
rank={}
def ge(i,j,t):
    if t==1: return neg(blue(i,j))
    if t==8 or blue(i,j) is True: return False
    return rank[i,j,t]
for i in range(n):
    for j in range(n):
        if i==j or blue(i,j) is True: continue
        for t in range(2,8):
            rank[i,j,t]=var()
            add(-rank[i,j,t],ge(i,j,t-1))
@lru_cache(None)
def between(a,b,c):
    # b lies between a and c: before(a,b) equals before(b,c).
    v,z=before(a,b),before(b,c)
    if type(v) is bool: return z if v else neg(z)
    if type(z) is bool: return v if z else neg(v)
    q=var()
    add(-q,-v,z);add(-q,v,-z);add(q,v,z);add(q,-v,-z)
    return q
for a,b,c in combinations(range(n),3):
    for j,k,i in ((a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)):
        if blue(i,j) is True or blue(j,k) is True: continue
        mid=between(min(i,j),k,max(i,j))
        if mid is False: continue
        for t in range(2,9):
            add(neg(mid),blue(i,j),neg(ge(j,k,t-1)),ge(i,j,t))

@lru_cache(None)
def oriented(a,b,c):
    # Cyclic orientation of a sorted triple of stable labels. When
    # a pair belongs to one chain, orientation flips exactly when
    # the remaining vertex falls between that pair.
    if c<17 or a>=17: return True
    if b<17: return neg(between(a,c,b))
    return neg(between(b,a,c))
def orient(a,b,c):
    q=oriented(*sorted((a,b,c)))
    return neg(q) if ((a>b)+(a>c)+(b>c))%2 else q
# For each quadruple, forbid its actual circular perimeter. With a as
# circular origin the order b,c,d or d,c,b holds iff the signs agree.
for a,b,c,d in combinations(range(n),4):
    for i,j,k in ((b,c,d),(b,d,c),(c,b,d)):
        perimeter=[neg(blue(v,z)) for v,z in ((a,i),(i,j),(j,k),(k,a))]
        if any(x is True for x in perimeter): continue
        v,z=orient(a,i,j),orient(a,j,k)
        add(*perimeter,neg(v),neg(z))
        add(*perimeter,v,z)

def limit(lits,bound):
    global top
    bound-=sum(x is True for x in lits)
    ls=[x for x in lits if type(x) is int]
    if bound<0: add(); return
    if bound>=len(ls): return
    counter=CardEnc.atmost(ls,bound,top_id=top,encoding=EncType.seqcounter)
    top=counter.nv; F.extend(counter.clauses)
for i in range(n): limit([blue(i,j) for j in range(n) if j!=i],16)

if mode=="control":
    units=[-e if red(absolute[i],absolute[j]) else e for (i,j),e in E.items()]
    units += [q if absolute[x]<absolute[j] else -q for (x,j),q in G.items()]
    with Minisat22(bootstrap_with=F) as s: assert s.solve(assumptions=units)
    print("Fixed K27 witness admitted with hub",H,"word",hex(word),"cut",u,flush=True)
    sys.exit()

name=f"{word:04x}-{u}"
raw=W/(name+".drup")
if mode=="solve":
    start=time.monotonic()
    print(name,"slots",slots,"vars",top,"clauses",len(F),flush=True)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        sat=s.solve()
        print(name,"SAT" if sat else "UNSAT (unchecked)",
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-start,2),flush=True)
        if not sat:
            s.prfile.seek(0)
            with raw.open("wb") as out: shutil.copyfileobj(s.prfile,out)
        else:
            pos={x for x in s.get_model() if x>0}
            order=sorted(range(n),key=lambda i:
                         (i,1,0) if i<17 else (sum(G[i,j] not in pos for j in range(17)),0,i))
            B={(i,j) for i,j in combinations(range(n),2) if edge(order[i],order[j]) in pos}
            mask=sum(1<<t for t,ij in enumerate(combinations(range(n),2)) if ij in B)
            print("lexicographic blue mask",hex(mask),flush=True)
            red=[[False]*n for _ in range(n)]
            for i,j in combinations(range(n),2): red[i][j]=red[j][i]=(i,j) not in B
            left=right=nine=four=cyc=0
            for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
                nine+=1
                if red[a][i]:
                    left+=red[i][b] and red[b][h] and red[h][c] and red[c][g] and red[g][d] and red[d][f] and red[f][e]
                    right+=red[a][h] and red[h][b] and red[b][g] and red[g][c] and red[c][f] and red[f][d] and red[d][e]
            for a,b,c,d in combinations(range(n),4):
                four+=1; cyc+=not(red[a][b] or red[b][c] or red[c][d] or red[a][d])
            print("nine-subsets,left,right,quadruples,cycles",nine,left,right,four,cyc,flush=True)
            assert (nine,left,right,four,cyc)==(6906900,0,0,20475,0)
            (W/(name+".witness")).write_text(hex(mask)+"\n")
else:
    h=hashlib.sha256(); count=0; root=empty=False; live={}
    s=Minisat22(bootstrap_with=F)
    with raw.open("rb") as pf, gzip.open(W/(name+".rup.gz"),"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "):
                live.pop(tuple(sorted(map(int,line.split()[1:-1]))),None)
                continue
            xs=list(map(int,line.split()))
            assert xs and xs.pop()==0
            if not root:
                ok,_=s.propagate(assumptions=[-x for x in xs])
                assert not ok,(name,"non-RUP",count+1)
            count+=1;out.write(line);h.update(line)
            if not xs: empty=True; break
            if not root:
                root=not s.add_clause(xs,no_return=False)
                live[tuple(sorted(xs))]=xs
                if count%40000==0 and not root:
                    s.delete();s=Minisat22(bootstrap_with=F)
                    for cl in live.values():
                        if not s.add_clause(cl,no_return=False): root=True;break
    s.delete();assert empty
    (W/(name+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    print(name,"CHECKED RUP additions",count,"sha256",h.hexdigest(),flush=True)
    raw.unlink()
''')
print("Replay directory:",w,flush=True)
end=time.monotonic()+284
def run(mode,word,cut,budget):
    left=min(budget,end-time.monotonic())
    if left<1: return False
    try:
        subprocess.run([sys.executable,"-u",str(p),mode,word,str(cut)],timeout=left,check=True)
        return True
    except subprocess.TimeoutExpired:
        print(word,cut,mode,"timeout; unresolved",flush=True)
        return False

if run("control","00ff",0,15):
    for word,cut,sec in (("00ff",0,62),("00ff",1,55),("00ff",8,45),("01bf",5,40),("035f",6,40),("099f",4,35)):
        if end-time.monotonic()<2: break
        if run("solve",word,cut,sec):
            if (w/f"{word}-{cut}.witness").exists(): break
            run("check",word,cut,68)
print("Certified templates:",[x.stem for x in sorted(w.glob("*.checked"))],flush=True)
```
