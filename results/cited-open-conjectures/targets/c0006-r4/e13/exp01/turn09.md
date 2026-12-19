```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
from tempfile import TemporaryDirectory
from pathlib import Path
from array import array
from hashlib import file_digest, sha256
from math import comb
from time import monotonic
import shutil, subprocess
import pysolvers
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

# Stateless continuation of turn 8. Rebuild the CNFs, compare branch 1
# byte-for-byte by hash, then generate and replay LRAT for branches 16–19.
N = 38
V = range(N)
pairs = list(combinations(V,2))
E = [[0]*N for _ in V]
for i,(a,b) in enumerate(pairs,1):
    E[a][b] = E[b][a] = i
T = 704
rp = list(combinations(range(6),2))

def ap(B):
    p = B
    for t in range(4):
        if t%2:
            p = [b & ((1<<(x.bit_length()-1))-1) if x else 0 for b,x in zip(B,p)]
        else:
            q = []
            seen = 0
            for b,x in zip(B,p):
                q.append(b&seen)
                seen |= x
            p = q
    return any(p)

def profiles():
    W = defaultdict(set)
    D = defaultdict(set)
    for low in combinations(range(10),5):
        w = tuple(int(i not in low) for i in range(10))
        if any(2*sum(w[:i])>i for i in range(11)): continue
        for c in range(11):
            h,k = c-sum(w[:c]),sum(w[:c])
            seq = list(range(c,10))+list(range(c))
            if any(all(w[min(x,y)]>=w[max(x,y)] for x,y in
                       ((a,f),(f,b),(b,e),(e,z),(z,d)))
                   for a,b,z,d,e,f in combinations(seq,6)): continue
            W[h,k].add(w)
            for g in range(11):
                for pre in (0,1):
                    if not (g<=c if pre else g>=c): continue
                    cyc = [-2]+list(range(g))+[-1]+list(range(g,10))
                    t = 1+c+pre
                    seq2 = cyc[t:]+cyc[:t]
                    for early in (0,1):
                        B = [0]*12
                        for i,j in combinations(range(12),2):
                            x,y = sorted((seq2[i],seq2[j]))
                            if (y==-1 if x==-2 else (y<g)==bool(early)
                                if x==-1 else w[x]>=w[y]):
                                B[i] |= 1<<j
                        if not ap(B):
                            D[h,k,pre,early].add((g-sum(w[:g]),sum(w[:g])))
    parts = [tuple(reversed(t)) for t in combinations_with_replacement(range(6),6)]
    for H in parts:
        if any(not W[H[r],H[s]] for r,s in rp): continue
        m = sum(H)
        gaps = {(b,e):{sum(P) for P in parts
                       if all((p<=h if b else p>=h) for p,h in zip(P,H))
                       and all((P[r],P[s]) in D[H[r],H[s],b,e] for r,s in rp)}
                for b in (0,1) for e in (0,1)}
        pref = {(r,s):{int("1"+"".join(map(str,w[:i])),2)
                       for w in W[H[r],H[s]] for i in range(1,11)} for r,s in rp}
        keys = [[(u,r) for u in range(r)]+[(r,u) for u in range(r+1,6)] for r in range(6)]
        code = dict.fromkeys(rp,1)
        pos = [[] for _ in range(6)]
        sh = [set() for _ in range(6)]
        def dfs(i):
            if i==30:
                for r in range(6): sh[r].add(tuple(pos[r]))
                return
            for r in range(6):
                if len(pos[r]) >= (H[r] if i<m else 5): continue
                ks = keys[r]
                zz = [2*code[k]+(k[1]==r) for k in ks]
                if not all(z in pref[k] for k,z in zip(ks,zz)): continue
                for k,z in zip(ks,zz): code[k] = z
                pos[r].append(i); dfs(i+1); pos[r].pop()
                for k in ks: code[k] //= 2
        dfs(0)
        if all(sh): yield m,gaps,sh

class CNF:
    def __init__(self):
        self.n = T
        self.c = [[T]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*l):
        if T not in l: self.c.append([x for x in l if x!=-T])
    def cap(self,l,k):
        if len(l)>k:
            e = CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n = max(self.n,e.nv)
            self.c.extend(e.clauses)

def prefix(f,xs,cap):
    rows = [[T]+[-T]*cap]
    for i,x in enumerate(xs,1):
        o = rows[-1]
        n = [T]+[-T]*cap
        for j in range(1,min(cap,i)+1):
            y = n[j] = f.var()
            f.add(-o[j],y); f.add(-o[j-1],-x,y)
            f.add(-y,o[j],o[j-1]); f.add(-y,o[j],x)
        rows.append(n)
    return rows

def base():
    f = CNF()
    P = list(profiles())
    assert len(P)==36
    d8,exc = [],[]
    @lru_cache(None)
    def clique(q):
        if len(q)<2: return T
        z = f.var()
        for u,v in combinations(q,2): f.add(-z,-E[u][v])
        if len(q)==5:
            for x in V:
                if x in q: continue
                vs = sorted((*q,x))
                tr = [vs[i] for i in (0,5,1,4,2,3)]
                i = tr.index(x)
                f.add(-z,*[E[x][u] for u in tr[max(0,i-1):i]+tr[i+1:i+2]])
        return z
    @lru_cache(None)
    def opt(q):
        if T in q: return T
        if len(q)==1: return q[0]
        z = f.var(); f.add(-z,*q)
        return z
    for a in V:
        O = [(a+1+i)%N for i in range(37)]
        cut = 37-a
        rows = prefix(f,[-E[a][u] for u in O],10)
        ds = rows[-1]
        f.add(ds[7]); d8.append(ds[8]); exc.extend(ds[8:])
        gates = []
        def exact(z,row,k):
            f.add(-z,row[k]); f.add(-z,-row[k+1])
        for m,D,S in P:
            holes = cut-m
            if not 0<=holes<=7: continue
            for j in range(8):
                ep = min(j,holes)
                ns = {(1,1):ep,(0,1):j-ep,(1,0):holes-ep,(0,0):7-j-holes+ep}
                if any(n and not D[key] for key,n in ns.items()): continue
                L = max((g for key,n in ns.items() if n and key[1] for g in D[key]),default=0)
                U = min((g for key,n in ns.items() if n and not key[1] for g in D[key]),default=30)
                assert L<=3 and U>=25
                z = f.var(); gates.append(z)
                exact(z,rows[cut],holes); exact(z,rows[j+L],j)
                for t in range(L,U): f.add(-z,E[a][O[j+t]])
                for shapes in S:
                    opts = tuple(sorted({clique(tuple(sorted(O[t+j] for t in q if L<=t<U)))
                                         for q in sorted(shapes)}))
                    f.add(-z,opt(opts))
        f.add(ds[8],*gates)
        for t,x in enumerate(O):
            if 10<=t<25: f.add(ds[8],E[a][x])
            else:
                for y in (O[:t] if t<10 else O[t+1:]):
                    f.add(ds[8],E[a][x],-E[a][y],-E[x][y])
    f.cap(exc,18); f.cap(d8,18)
    Q = {(i,j):E[i][j] for i,j in pairs}
    for size in range(3,8):
        P = {}
        for i in range(N-7):
            for j in range(i+size-1,N-(8-size)):
                z = P[i,j] = f.var()
                for h in range(i+size-2,j): f.add(-Q[i,h],-E[h][j],z)
        Q = P
    for (i,h),z in Q.items():
        for j in range(h+1,N): f.add(-z,-E[h][j],-E[i][j])
    for q in combinations(range(17),8):
        vs = [x+3*i for i,x in enumerate(q)]
        if N-vs[-1]+vs[0]>=4: f.add(*[-E[vs[t-1]][vs[t]] for t in range(8)])
    Q = dict.fromkeys(pairs,T)
    for r in range(4):
        P = {}
        for v in V:
            seen = -T
            seq = ([(u,v) for u in range(v)] if r%2==0 else [(v,u) for u in range(37,v,-1)])
            for i,j in seq:
                P[i,j] = seen
                if Q[i,j]!=-T:
                    z = f.var(); f.add(-seen,z); f.add(-Q[i,j],E[i][j],z); seen=z
        Q = P
    for (i,j),z in Q.items(): f.add(-z,E[i][j])
    return f,d8

def ranks(f,a):
    O = [(a+1+i)%N for i in range(37)]
    G = {v:[E[a][v]]+[f.var() for _ in range(5)]+[-T] for v in O}
    for g in G.values():
        for r in range(5): f.add(-g[r+1],g[r])
    for u,v in combinations(O,2):
        for r in range(6): f.add(-E[u][v],-G[u][r],-G[v][0],G[v][r+1])
    for r in range(6):
        group = []
        for g in G.values():
            z = f.var(); group.append(z)
            f.add(-z,g[r]); f.add(-z,-g[r+1]); f.add(z,-g[r],g[r+1])
        f.cap(group,5)
    return G

def branch(F,D,s):
    f = CNF(); f.n=F.n; f.c=F.c.copy()
    a,b = 2*s,2*s+1
    for i in range(s): f.add(D[2*i],D[2*i+1])
    f.add(-D[a]); f.add(-D[b])
    A,B = ranks(f,a),ranks(f,b)
    O = [(b+1+i)%N for i in range(36)]
    for x in O:
        for r in range(6): f.add(-E[a][b],-B[x][r],-A[x][0],A[x][r+1])
    for u,v in combinations(O,2):
        for r in range(6):
            f.add(-E[a][b],-E[u][v],-B[u][r],-A[v][0],A[v][min(6,r+2)])
    return f

def serialize(f,path):
    guard = f.var()
    orig = []
    for raw in f.c:
        c = list(dict.fromkeys(raw))
        if any(-x in c for x in c): continue
        assert c
        orig.append(c+[-guard] if len(c)==1 else c)
    orig.append([guard])
    buf = array("i",[f.n,len(orig)])
    for c in orig: buf.extend(c); buf.append(0)
    with path.open("wb") as fd: buf.tofile(fd)
    return orig,sha256(buf).hexdigest()

def counts(mask):
    R = [[False]*N for _ in V]
    for i,(a,b) in enumerate(pairs): R[a][b]=R[b][a]=bool(mask>>i&1)
    mc = 0
    for a in V:
        d = [int(x>a and R[a][x]) for x in V]
        for _ in range(6):
            d = [sum(d[h] for h in range(a+1,x) if R[h][x]) for x in V]
        mc += sum(d[x] for x in range(a+1,N) if R[a][x])
    return mc,sum(not(R[a][f] or R[f][b] or R[b][e] or R[e][c] or R[c][d])
                  for a,b,c,d,e,f in combinations(V,6))

checker = r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
FILE *pf;
[[noreturn]] void fail(const char *msg){fprintf(stderr,"LRAT: %s\n",msg);exit(2);}
int token(){
    int c;do{c=getc_unlocked(pf);}while(c>=0 && c<=32);
    if(c==EOF)fail("unexpected EOF");
    if(c=='d')return -2147483647;
    int sign=1;
    if(c=='-'){sign=-1;c=getc_unlocked(pf);}
    if(c<'0'||c>'9')fail("expected digit");
    int n=0;
    do{n=n*10+c-'0';c=getc_unlocked(pf);}while(c>='0'&&c<='9');
    return sign*n;
}
int main(int argc,char**argv){
    FILE *db=fopen(argv[1],"rb");pf=fopen(argv[2],"rb");
    int n,m;
    if(!db||!pf||fread(&n,4,1,db)!=1||fread(&m,4,1,db)!=1)fail("header");
    vector<int> pool(1,0),off(1,0),val(n+1,0),cl;
    for(int i=1;i<=m;++i){
        off.push_back(pool.size());int x;
        do{if(fread(&x,4,1,db)!=1||abs(x)>n)fail("original");pool.push_back(x);}while(x);
    }
    fclose(db);
    int last=m,stamp=0;long long uses=0;
    for(;;){
        int id=token(),x=token();
        if(x==-2147483647){while((x=token())>0);if(x)fail("bad deletion");continue;}
        if(id<=last||id>last+10000000)fail("nonincreasing addition ID");
        last=id;++stamp;cl.clear();bool conflict=false;
        auto put=[&](int lit){
            int a=abs(lit);
            if(a>n){n=a;val.resize(n+1);}
            int s=lit>0?stamp:-stamp;
            if(val[a]==-s)conflict=true;else val[a]=s;
        };
        while(x){if(x==-2147483647)fail("bad literal");cl.push_back(x);put(-x);x=token();}
        for(int h;(h=token());){
            if(h<=0)fail("non-RUP hint");
            if(conflict)continue;
            if(h>=(int)off.size()||!off[h])fail("unknown hint");
            int u=0;bool skip=false;
            for(int j=off[h];pool[j];++j){
                int y=pool[j],s=y>0?stamp:-stamp,v=val[abs(y)];
                if(v==s){skip=true;break;}
                if(v!=-s){if(u&&u!=y){skip=true;break;}u=y;}
            }
            if(skip)continue;
            ++uses;if(u)put(u);else conflict=true;
        }
        if(!conflict)fail("non-RUP addition");
        if(cl.empty()){printf("%d %lld\n",stamp,uses);return 0;}
        off.resize(id+1);off[id]=pool.size();
        pool.insert(pool.end(),cl.begin(),cl.end());pool.push_back(0);
    }
}
'''

with TemporaryDirectory() as td:
    wd = Path(td)
    src,exe,db,proof = (wd/n for n in ("check.cpp","check","cnf.bin","proof.lrat"))
    src.write_text(checker)
    subprocess.run([shutil.which("c++"),"-O3",str(src),"-o",str(exe)],check=True)
    F,D = base()
    assert (F.n,len(F.c))==(22176,160067)
    _,reference = serialize(branch(F,D,0),db)
    assert reference=="0efd17bbef9bcd5cfc192fc1da6678c83a18d5315445ac6faba8ac4c6f64a023"
    del _
    print("branch 1 CNF matches turn 8:",reference,flush=True)
    rows = []
    for s in range(15,19):
        t0 = monotonic()
        f = branch(F,D,s)
        orig,ch = serialize(f,db)
        assert f.n==24911 and len(orig)==177850+s
        with Cadical195() as solver:
            solver.configure({"lrat":1,"binary":0,"factor":0,"condition":0,"block":0})
            with proof.open("w+b") as trace:
                pysolvers.cadical195_tracepr(solver.cadical,trace)
                solver.append_formula(orig)
                if solver.solve():
                    ps = {x for x in solver.get_model() if x>0}
                    mask = sum(1<<j for j in range(len(pairs)) if j+1 in ps)
                    cc = counts(mask)
                    print("independent red MC8 / blue AP6:",cc,"of",comb(N,8),comb(N,6),flush=True)
                    assert cc==(0,0)
                    print("VERIFIED red mask",format(mask,"x"),"red edges",mask.bit_count(),flush=True)
                    break
                solver.delete()
        checked = subprocess.run([str(exe),str(db),str(proof)],capture_output=True,text=True)
        if checked.returncode: raise RuntimeError((s+1,checked.stderr))
        adds,hints = map(int,checked.stdout.split())
        with proof.open("rb") as fd: ph = file_digest(fd,"sha256").hexdigest()
        row = (s+1,f.n,len(orig),adds,hints,ch,ph)
        rows.append(row)
        print("CHECKED",*row,"seconds",round(monotonic()-t0,2),flush=True)
    if len(rows)==4:
        first = "30d8a079e579c5c802d642bf6e65f779ead248bfd2992c2538d3fd698a2cba97"
        last = sha256("".join(" ".join(map(str,r))+"\n" for r in rows).encode()).hexdigest()
        print("checked branches: 1–19; RUP additions",16009963+sum(r[3] for r in rows),
              "unit/conflict hints",263435447+sum(r[4] for r in rows),
              "block manifests (1–15, 16–19)",first,last,
              "SHA256(raw digest 1 || raw digest 2)",
              sha256(bytes.fromhex(first+last)).hexdigest(),flush=True)
```
