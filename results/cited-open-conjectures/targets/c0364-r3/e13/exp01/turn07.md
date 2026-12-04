```python
import itertools, subprocess, tempfile, shutil
from pathlib import Path

# Condition on the twelve non-tip residues. The three groups of three
# tip residues are then independent for the following necessary test:
# the tight rows must have full rank on each six-column corner cap.
# Count the resulting exclusions over ALL 3^21 masks, without making
# any assumption about the size of the integral boundary.
V = [(i,j) for i in range(9) for j in range(9-i)]
I = [p for p in V if min(*p,8-sum(p))>0]
bar = [(i-1,j-1,7-i-j) for i,j in I]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p):
    return {(p[0]+a,p[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A = [[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
J = [i for i,b in enumerate(bar) if b[0]>=3]
tip = [i for i,b in enumerate(bar) if b[0]>=4]
rows = [i for i,a in enumerate(A) if any(a[j] for j in J)]
K = sorted({j for i in rows for j,a in enumerate(A[i]) if a})
others = [j for j in K if j not in tip]
assert all(max(bar[j][1:])<4 for j in K)
rot = [[bar.index(b[t:]+b[:t]) for b in bar] for t in range(3)]
core = [i for i,b in enumerate(bar) if max(b)<4]
groups = [[core.index(rot[t][j]) for j in others] for t in range(3)]
Jr = [[A[i][j] for j in J] for i in rows]
Kr = [[A[i][j] for j in others+tip] for i in rows]
# Each tight row at a charged endpoint prescribes the sign of the
# opposite-pair slack difference there. Use only sites at which all six
# neighbor residues are known. With charge zero we impose no extra
# constraint; this deliberately relaxes the actual hive problem.
qr, ep = [], []
for j,p in enumerate(I):
    e = [E.index(tuple(sorted((p,(p[0]+a,p[1]+b))))) for a,b in D]
    v = [A[e[0]][l]-A[e[3]][l] for l in range(21)]
    if all(not x or l in K for l,x in enumerate(v)) and any(i in rows for i in e):
        qr.append([v[l] for l in others+tip])
        ep.append([[rows.index(e[a]) for a in parity if e[a] in rows]
                   for parity in ((0,2,4),(1,3,5))])
assert len(rows)<=64 and len(tip)==3 and len(J)==6
print("cap columns, relevant rows, relevant residues, shared digits, known charges:",
      len(J),len(rows),len(K),len(others),len(ep),flush=True)

def init(x):
    return '{'+','.join(init(y) if isinstance(y,(list,tuple)) else str(y) for y in x)+'}'
def split(t):
    return [sum(1<<j for j in p) for p in t]
s = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int NR=@NR,NK=@NK,NC=@NC,NQ=@NQ;
int J[NR][6]=@J,K[NR][NK]=@K,Q[NQ][NK]=@Q,group[3][NC]=@G;
U sides[NQ][2]=@SIDES,cols[6];
int pw[22],charge[NQ]; long long ranks=0,branches=0;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
// For six columns Hadamard gives |det|<=64, so modulus 127 is exact.
int inv[127],piv[6][6];
bool full(U z){
 for(int j=0;j<6;j++)if(!(z&cols[j]))return false;
 if(__builtin_popcountll(z)<6)return false;
 ranks++;int B[6][6]={},rk=0;
 while(z){
  int i=__builtin_ctzll(z);z&=z-1;int a[6];
  for(int j=0;j<6;j++)a[j]=J[i][j]==-1?126:J[i][j];
  for(int j=0;j<6;j++)if(a[j]){
   if(!B[j][j]){
    if(++rk==6)return true;
    int f=inv[a[j]];for(int l=j;l<6;l++)B[j][l]=a[l]*f%127;
    break;
   }
   int f=127-a[j];for(int l=j;l<6;l++)a[l]=(a[l]+f*B[j][l])%127;
  }
 }
 return false;
}
bool possible(U z,unsigned active,int budget){
 if(!full(z))return false;
 if(!budget)return true;
 int t=-1,best=0;
 while(active){
  int j=__builtin_ctz(active);active&=active-1;
  int p=__builtin_popcountll(z&sides[j][0]),m=__builtin_popcountll(z&sides[j][1]);
  if(p&&m&&min(p,m)*8+p+m>best){best=min(p,m)*8+p+m;t=j;}
 }
 if(t<0)return true;
 branches++;
 unsigned remaining=0;for(int j=0;j<NQ;j++)if(charge[j]&&j!=t)remaining|=1u<<j;
 return possible(z&~sides[t][0],remaining,budget-1)||
        possible(z&~sides[t][1],remaining,budget-1);
}
struct Rec{unsigned char by[4]={};};
int main(){
 pw[0]=1;for(int i=1;i<=19;i++)pw[i]=pw[i-1]*3;
 for(int i=1;i<127;i++)for(int j=1;j<127;j++)if(i*j%127==1)inv[i]=j;
 for(int i=0;i<NR;i++)for(int j=0;j<6;j++)if(J[i][j])cols[j]|=U(1)<<i;
 vector<Rec> tab(pw[NC]);
 int tiptr[27][3],wt[27],rt[NR][27]={},qt[NQ][27]={};
 for(int h=0;h<27;h++){
  wt[h]=0;
  for(int j=0;j<3;j++){int d=tiptr[h][j]=h/pw[j]%3;wt[h]+=d!=0;
   for(int i=0;i<NR;i++)rt[i][h]+=K[i][NC+j]*d;
   for(int i=0;i<NQ;i++)qt[i][h]+=Q[i][NC+j]*d;
  }
 }
 long long survivors=0;int done=0;
 for(int a=0;a<pw[NC];a++){
  int base[NR]={},qb[NQ]={};
  for(int j=0;j<NC;j++){
   int d=a/pw[j]%3;
   for(int i=0;i<NR;i++)base[i]+=K[i][j]*d;
   for(int i=0;i<NQ;i++)qb[i]+=Q[i][j]*d;
  }
  for(int h=0;h<27;h++){
   U z=0;for(int i=0;i<NR;i++)if((base[i]+rt[i][h])%3==0)z|=U(1)<<i;
   unsigned act=0;
   for(int j=0;j<NQ;j++){charge[j]=(qb[j]+qt[j][h])%3;if(charge[j])act|=1u<<j;}
   if(possible(z,act,NQ)){tab[a].by[wt[h]]++;survivors++;}
  }
  done++;
  if((a&8191)==0 && sec()>200){
   printf("partial cap table: %d of %d contexts; oriented local survivors=%lld elapsed=%.2f\n",done,pw[NC],survivors,sec());
   return 0;
  }
 }
 printf("complete cap table: %d contexts, %lld/%d accepted; exact rank tests=%lld sign branches=%lld elapsed=%.2f\n",
         done,survivors,pw[NC]*27,ranks,branches,sec());fflush(stdout);
 long long hist[22]={},all=0;
 for(int a=0;a<pw[12];a++){
  int d[12],w=0,id[3]={};for(int j=0;j<12;j++){d[j]=a/pw[j]%3;w+=d[j]!=0;}
  for(int t=0;t<3;t++)for(int l=0;l<NC;l++)id[t]+=pw[l]*d[group[t][l]];
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)
   hist[w+i+j+k]+=int(tab[id[0]].by[i])*int(tab[id[1]].by[j])*int(tab[id[2]].by[k]);
 }
 for(int k=0;k<=21;k++)all+=hist[k];
 printf("globally admissible masks after corner tests, including zero: %lld of 10460353203\n",all);
 printf("by support k=0..21:");for(auto h:hist)printf(" %lld",h);printf("\n");
}
'''.replace('@NR',str(len(rows))).replace('@NK',str(len(K))).replace('@NC',str(len(others))).replace('@NQ',str(len(ep))).replace('@J',init(Jr)).replace('@K',init(Kr)).replace('@Q',init(qr)).replace('@G',init(groups)).replace('@SIDES',init([split(p) for p in ep]))
with tempfile.TemporaryDirectory(prefix="hive_cap_") as tmp:
    exe = str(Path(tmp)/'run')
    cc = shutil.which('g++') or shutil.which('clang++')
    b = subprocess.run([cc,'-x','c++','-','-std=c++17','-O3','-march=native','-o',exe],
                       input=s,text=True,capture_output=True,timeout=35)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        subprocess.run([exe],check=True,timeout=240)
```
