```python
from itertools import permutations, product, combinations_with_replacement
from math import prod
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil, subprocess

G = [p for p in permutations(range(4))
     if sum(p[a] > p[b] for a in range(4) for b in range(a+1, 4)) % 2 == 0]
mul = [[G.index(tuple(g[h[i]] for i in range(4))) for h in G] for g in G]
inv = [row.index(0) for row in mul]
s, t = G.index((1,0,3,2)), G.index((1,2,0,3))
H = [[0], [0,s], [0,t,mul[t][t]]]
n = len(H)
act, rep = [], []
for h in H:
    C = sorted({frozenset(mul[g][k] for k in h) for g in range(12)}, key=min)
    rep.append(list(map(min,C)))
    act.append([[C.index(frozenset(mul[g][k] for k in A)) for A in C]
                for g in range(12)])
def bits(S):
    return sum(1 << x for x in set(S))
def elems(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b
def shift(m, p):
    return bits(p[x] for x in elems(m))
def orbital_pairs(i,j):
    fs = sorted({bits(act[j][g][x] for g in H[i]) for x in range(len(rep[j]))})
    return [(f, bits(x for x,g in enumerate(rep[i]) if f >> act[j][inv[g]][0] & 1))
            for f in fs]

pairs = list(combinations_with_replacement(range(n),2))
opts, patterns = {}, {}
for i,j in pairs:
    ab = orbital_pairs(i,j)
    if i == j:
        ab = [(a,b) for a,b in ab if a < b]
    oo = []
    for z in product(range(3), repeat=len(ab)):
        f = sum(a for (a,b),c in zip(ab,z) if c == 1)
        r = sum(b for (a,b),c in zip(ab,z) if c == 2)
        if i == j:
            f = r = f | r
        oo.append((f,r))
    assert len(set(oo)) == 3**len(ab)
    opts[i,j] = oo
    patterns[i,j] = sorted({a for a,b in oo})
    patterns[j,i] = sorted({b for a,b in oo})
print("orbit sizes:",list(map(len,rep)), "pair order:",pairs,
      "numbers of states:",[len(opts[p]) for p in pairs], flush=True)

# The colors of the six points relative to the regular identity encode *both*
# directions of block 01. Right translations on the regular orbit act on
# those colors by the left action on the six points; all other blocks are free.
a01 = orbital_pairs(0,1)
def incoming_at_id(r):
    return sum(a for a,b in a01 if r & b)
def canon01(f,r):
    h = incoming_at_id(r)
    return min((shift(f,p), shift(h,p)) for p in act[1])
freq = {}
for f,r in opts[0,1]:
    k = canon01(f,r)
    freq[k] = freq.get(k,0)+1
assert sum(freq.values()) == 729
print("01 color classes:",len(freq), flush=True)

src = ['#include <cstdio>\n#include <cstdlib>\n#include <algorithm>\nusing namespace std;']
def array(name, vals):
    src.append('static const unsigned short '+name+'[]={'+','.join(map(str,vals))+'};')
def dn(i,j):
    return 'd%d%d'%(i,j)
def vn(i,j):
    return 'v%d%d'%(i,j)
def tn(i,k,j):
    return 't%d%d%d'%(i,k,j)
for (i,j),masks in patterns.items():
    array(dn(i,j),masks)
for i in range(n):
    for k in range(n):
        for j in range(n):
            tbl = []
            for f in patterns[i,k]:
                for b in patterns[k,j]:
                    v = 0
                    for x in elems(f):
                        v |= shift(b,act[j][rep[k][x]])
                    tbl.append(v)
            array(tn(i,k,j),tbl)
counts = {}
for i,j in pairs:
    fw, bw, mult = [], [], []
    for f,r in opts[i,j]:
        m = 1
        if (i,j) == (0,1):
            c = canon01(f,r)
            if c != (f,incoming_at_id(r)):
                continue
            m = freq[c]
        fw.append(patterns[i,j].index(f))
        bw.append(patterns[j,i].index(r))
        mult.append(m)
    array('p%d%d'%(i,j),fw)
    if i != j:
        array('p%d%d'%(j,i),bw)
    if (i,j) == (0,1):
        array('mult',mult)
    counts[i,j] = len(fw)

src.append(r'''
// With no one-row certificate, enumerate extreme rays of
// { y >= 0 : y^T Q <= 0 }. A nonzero such cone is pointed; an extreme
// ray lies on two independent active planes. Cross products are exact.
static int certificate(int q[3][3]){
  int b[6][3]={{1,0,0},{0,1,0},{0,0,1}};
  for(int i=0;i<3;i++){
    if(max(q[i][0],max(q[i][1],q[i][2]))<=0) return 1;
    for(int j=0;j<3;j++) b[3+j][i]=-q[i][j];
  }
  int best=4;
  for(int k=0;k<6;k++) for(int l=k+1;l<6;l++){
    int y[3];
    for(int i=0;i<3;i++)
      y[i]=b[k][(i+1)%3]*b[l][(i+2)%3]-b[k][(i+2)%3]*b[l][(i+1)%3];
    if(max(y[0],max(y[1],y[2]))<=0) for(int& v:y) v=-v;
    if(min(y[0],min(y[1],y[2]))<0) continue;
    int nn=(y[0]>0)+(y[1]>0)+(y[2]>0);
    if(!nn || nn>=best) continue;
    bool ok=true;
    for(int j=0;j<3;j++)
      if(y[0]*q[0][j]+y[1]*q[1][j]+y[2]*q[2][j]>0) ok=false;
    if(ok){best=nn; if(nn==2) return 2;}
  }
  return best;
}
int main(){
  long long census[5]={}, reps=0;
''')
order = [(0,1),(0,2),(1,2),(1,1),(2,2),(0,0)]
for i,j in order:
    idx = 'h%d%d'%(i,j)
    src.append('for(int %s=0;%s<%d;++%s){'%(idx,idx,counts[i,j],idx))
    for a,b in sorted({(i,j),(j,i)}):
        src.append('int %s=p%d%d[%s];'%(vn(a,b),a,b,idx))
src.append('int q[3][3];')
for i in range(n):
    for j in range(n):
        d = dn(i,j)+'['+vn(i,j)+']'
        ss = [tn(i,k,j)+'['+vn(i,k)+'*'+str(len(patterns[k,j]))+'+'+vn(k,j)+']'
              for k in range(n)]
        src.append('q[%d][%d]=2*__builtin_popcount(%s)-__builtin_popcount(%s);'%
                   (i,j,d,'|'.join([d]+ss)))
src.append('int c=certificate(q); ++reps; census[c]+=mult[h01];')
src.append('if(c==4){ puts("NO DUAL: quotient, then first masks");'
           'for(auto& row:q) printf("%d %d %d\\n",row[0],row[1],row[2]);')
for i in range(n):
    for j in range(n):
        src.append('printf("%d ",%s[%s]);'%(dn(i,j),vn(i,j)))
src.append('puts(""); return 0; }'+'}'*len(order))
total = prod(len(v) for v in opts.values())
src.append('printf("representatives tested: %lld; named counts by minimum dual support:'
           ' %lld %lld %lld\\n",reps,census[1],census[2],census[3]);'
           'return census[1]+census[2]+census[3]==%d ? 0 : 1;}'%total
           if False else
           'printf("representatives tested: %lld; named counts by minimum dual support:'
           ' %lld %lld %lld\\n",reps,census[1],census[2],census[3]);'
           'return census[1]+census[2]+census[3]=='+str(total)+' ? 0 : 1;}')
with TemporaryDirectory() as td:
    path = Path(td)/'census.cpp'
    path.write_text('\n'.join(src))
    exe = str(Path(td)/'census')
    subprocess.run([shutil.which('g++') or 'clang++','-std=c++17','-O3',
                    str(path),'-o',exe],check=True)
    subprocess.run([exe],check=True)
```
