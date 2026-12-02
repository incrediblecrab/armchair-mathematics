```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from time import monotonic
import os, subprocess
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Glucose4, Minisat22

# A blue edge has a longest outside-in alternating prefix ending there,
# of length t=1,...,5. For odd t its high endpoint owns it: a second
# such edge further inward in that column would have length >=t+1.
# For even t use its low endpoint and the row. At most 27-t endpoints
# can own a length-t edge, by the space needed for the prefix.
# Thus blue edges <=120. A red neighbourhood, ordered clockwise after
# its pivot, has no red increasing path on FOUR vertices, since the
# pivot would close a red MC5. Its three path-rank classes are blue
# cliques, each of size <=6. Thus blue degree >=8 at EVERY vertex.
# Sum of blue degrees <=240: at least three vertices have degree 8,
# and each has exactly six red neighbours at each of the three ranks.

# Enumerate the possible rank words for such a saturated pivot. A
# descent or tie in the clockwise order is necessarily a blue pair.
# In every prefix, count(1)>=count(2)>=count(3), since a prefix of
# higher ranks followed by a suffix of lower ranks is a blue clique.
src = r'''
#include <algorithm>
#include <cstdio>
using namespace std;
int w[18],ct[3],valid[19],words;
unsigned row[18],below[18];
bool avoids(int start){
    for(int i=0;i<18;i++)row[i]=0;
    for(int i=0;i<18;i++)for(int j=i+1;j<18;j++){
        int a=(start+i)%18,b=(start+j)%18;
        if(a<b?w[a]>=w[b]:w[b]>=w[a])row[i]|=1u<<j;
    }
    // f is the central high vertex. Look for an outer b before an
    // inner c, each blue to f, in the actual linear (not cyclic) order.
    unsigned prev[18]={},outer[18]={};
    for(int b=0;b<18;b++){
        unsigned common=row[b]&prev[b];
        for(int f=b+4;f<=16;f++)
            if((row[b]>>f&1) && (common>>(f+1)))outer[f]|=1u<<b;
        for(int c=b+1;c<18;c++)prev[c]|=row[b];
    }
    for(int c=2;c<=13;c++){
        unsigned inner=0;
        for(int d=c+1;d<18;d++)inner|=row[c]&row[d]&~below[d+1];
        for(int f=c+3;f<=16;f++)
            if((outer[f]&below[c]) && (row[c]>>f&1) && (inner&below[f]))return false;
    }
    return true;
}
void rec(int p){
    if(p==18){
        words++;
        for(int s=0;s<18;s++)if(avoids(s))valid[s]++;
        return;
    }
    for(int h=0;h<3;h++)if(ct[h]<6 && (!h||ct[h]<ct[h-1])){
        w[p]=h;ct[h]++;rec(p+1);ct[h]--;
    }
}
int main(){
    for(int i=0;i<=17;i++)below[i]=(1u<<i)-1;
    rec(0);
    printf("ballot words %d; admissible by start offset:",words);
    for(int s=0;s<18;s++)printf(" %d",valid[s]);
    puts("");
}
'''
# For d=17 no e>d exists; allocate below[18] for that empty mask.
src = src.replace("below[18];","below[19];").replace("i<=17;i++)below","i<=18;i++)below")
with TemporaryDirectory(prefix="mc5-words-") as tmp:
    p = Path(tmp)/"w.cpp"
    p.write_text(src)
    exe = str(p.with_suffix(""))
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    print(subprocess.check_output([exe],text=True).strip(),flush=True)

n = 27
V = range(n)
E = {p:u for u,p in enumerate(combinations(V,2),1)}
def edge(i,j):
    return E[min(i,j),max(i,j)]
F = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv
def step(old,*term):
    if old is None and len(term)==1:
        return term[0]
    v = fresh()
    prev = [] if old is None else [old]
    if prev:
        F.append([-old,v])
    F.append([-x for x in term]+[v])
    for x in term:
        F.append([-v]+prev+[x])
    return v

P = {}
for i in V:
    for dist in range(2,n-2):
        j = (i+dist)%n
        p = P[i,j] = fresh()
        for d in range(1,dist):
            h = (i+d)%n
            F.append([-edge(i,h),-edge(h,j),p])
for i,h in P:
    dist = (h-i)%n
    for d in range(2,n-dist):
        j = (h+d)%n
        F.append([-P[i,h],-P[h,j],-edge(i,j)])

A,O,D,I = {},{},{},{}
for g in range(6,n):
    prev = None
    for b in range(1,g-4):
        prev = A[b,g] = step(prev,-E[b-1,g])
for b in range(1,n-5):
    prev = None
    for g in range(n-1,b+4,-1):
        prev = O[b,g-1] = step(prev,A[b,g],-E[b,g])
for e in range(4,n-2):
    prev = None
    for c in range(e-2,1,-1):
        prev = D[c,e] = step(prev,-E[c+1,e])
for c in range(2,n-4):
    prev = None
    for e in range(c+2,n-2):
        prev = I[c,e+1] = step(prev,D[c,e],-E[c,e])
for f in range(5,n-1):
    sfx = {}
    prev = None
    for c in range(f-3,1,-1):
        prev = sfx[c] = step(prev,I[c,f],-E[c,f])
    prev = None
    for b in range(1,f-3):
        prev = step(prev,O[b,f],-E[b,f])
        F.append([-prev,-sfx[b+1]])

def atmost(lits,k):
    global nv
    enc = CardEnc.atmost(lits,bound=k,top_id=nv,encoding=EncType.seqcounter)
    nv = max(nv,enc.nv)
    F.extend(enc.clauses)
base = (nv,len(F))
excess = []
sat = []
for v in V:
    incident = [edge(v,j) for j in V if j!=v]
    atmost(incident,18)
    with ITotalizer(lits=[-u for u in incident],ubound=13,top_id=nv) as tot:
        nv = tot.top_id
        F.extend(tot.cnf.clauses)
        excess.extend(tot.rhs[8:14])
        sat.append(-tot.rhs[8])
atmost(excess,24)
atmost([-x for x in sat],24)

# If this pivot has degree eight in blue, all 18 red neighbours fill
# three six-cliques. Encode the rank partition with clockwise order,
# conditionally, for every possible pivot; no pivot is fixed.
for v in V:
    sel = sat[v]
    cyc = [(v+j)%n for j in range(1,n)]
    ranks = {j:[fresh() for _ in range(3)] for j in cyc}
    for j in cyc:
        z = ranks[j]
        F.append([-sel,-edge(v,j),*z])
        for p in z:
            F.extend([[-p,sel],[-p,edge(v,j)]])
        for p,q in combinations(z,2):
            F.append([-p,-q])
    for i,j in combinations(cyc,2):
        for h in range(3):
            for k in range(h+1):
                F.append([-ranks[i][h],-ranks[j][k],-edge(i,j)])
    for k in range(3):
        atmost([ranks[j][k] for j in cyc],6)

raw = (f"p cnf {nv} {len(F)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
print("original",base,"unrestricted degree/rank CNF",nv,len(F),
      "sha256",sha256(raw).hexdigest(),flush=True)
hint = "000001111101111111111110100000000011111111111111111000000011111111111111111001111111111111111110100011111111111111111010111111111111111111010000010111111111111110001011111011111111001010111111111111010101111111111110000011111111111000000101111111000111111111110000100111111000101111111101011111110000000101000011111000001010011111000101001010000000000"
phases = [u if b=="1" else -u for u,b in zip(E.values(),hint,strict=True)]
r = dict(zip(E,map(int,hint)))
deg = [sum(not r[min(v,j),max(v,j)] for j in V if v!=j) for v in V]
print("near-miss blue edge count",sum(deg)//2,"blue degrees",deg,flush=True)
clock = monotonic()
s = Glucose4(bootstrap_with=F,with_proof=True)
s.set_phases(phases)
ans = None
while ans is None and monotonic()-clock<210:
    s.conf_budget(18000)
    ans = s.solve_limited()
print("unrestricted",ans,s.accum_stats(),"seconds",round(monotonic()-clock,2),flush=True)
if ans is True:
    m = set(s.get_model())
    bits = "".join("1" if u in m else "0" for u in E.values())
    r = dict(zip(E,map(int,bits),strict=True))
    reds = sum(r[a,b]&r[b,c]&r[c,d]&r[d,e]&r[a,e]
               for a,b,c,d,e in combinations(V,5))
    blues = sum(not(r[a,g]|r[b,g]|r[b,f]|r[c,f]|r[c,e]|r[d,e])
                for a,b,c,d,e,f,g in combinations(V,7))
    print("lex 1=red",bits,"red/80730 and blue/888030:",reds,blues,flush=True)
    assert (reds,blues)==(0,0)
    s.delete()
elif ans is None:
    s.delete()
else:
    fd = os.dup(s.prfile.fileno())
    s.delete()
    with os.fdopen(fd,"rb") as pf, Minisat22(bootstrap_with=F) as ck:
        pf.seek(0)
        h = sha256()
        additions = 0
        for line in pf:
            if line.startswith(b"d"):
                continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            c = row[:-1]
            ok,_ = ck.propagate(assumptions=[-x for x in c])
            assert not ok,(additions,c)
            additions += 1
            h.update(line)
            if not c:
                print("independent RUP verified through empty",additions,h.hexdigest(),flush=True)
                break
            ck.add_clause(c)
            if additions%2048==0 and monotonic()-clock>269:
                print("verified prefix only",additions,h.hexdigest(),flush=True)
                break
        else:
            raise RuntimeError("no empty clause")
```
