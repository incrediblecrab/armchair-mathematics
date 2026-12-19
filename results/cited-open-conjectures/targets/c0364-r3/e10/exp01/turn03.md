```python
import ctypes as C
import itertools
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import numpy as np

# Self-contained: no files from an earlier sandbox run are required.
work = Path(tempfile.mkdtemp(prefix="q4cert-", dir=".")).resolve()
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
pts = [(i,j) for i in range(8) for j in range(8-i)]
ip = [p for p in pts if min(*p,7-sum(p))>0]
def add(p,d): return (p[0]+d[0],p[1]+d[1])
def edge(p,q): return tuple(sorted((p,q)))
rows = {}
for p in pts:
    for k in range(3):
        q,u,v = (add(p,D[l%6]) for l in (k,k-1,k+1))
        if all(z in pts for z in (q,u,v)):
            rows[edge(p,q)] = [int(z==p)+int(z==q)-int(z==u)-int(z==v) for z in pts]
edges = sorted(rows)
F = np.array([rows[e] for e in edges],dtype=np.int8)
R = np.ascontiguousarray(F[:,[pts.index(p) for p in ip]])
hx = np.array([[edges.index(edge(p,add(p,d))) for d in D] for p in ip],dtype=np.int32)
assert R.shape==(63,15)
for a,b,c,d,e,f in hx:
    assert np.array_equal(F[a]-F[d],F[c]-F[f]) and np.array_equal(F[a]-F[d],F[e]-F[b])
V = np.arange(32768)
X = ((V[:,None]>>np.arange(15))&1).astype(np.int8)
Y = np.ascontiguousarray(X@R.T)
def packs(z):
    return np.ascontiguousarray(np.packbits(z,axis=1,bitorder="little")).view("<u8").ravel()
def pack15(z):
    return np.ascontiguousarray(np.packbits(z,axis=1,bitorder="little")).view("<u2").ravel().astype(np.int32)
od,hi = packs(Y%2),packs((Y//2)%2)
dY = Y[:,hx[:,0]]-Y[:,hx[:,3]]
do,dh = pack15(dY%2),pack15((dY//2)%2)
syms = []
for pi in itertools.permutations(range(3)):
    perm=[]
    for p in ip:
        v=(*p,7-sum(p))
        perm.append(ip.index((v[pi[0]],v[pi[1]])))
    syms.append(X@(1<<np.array(perm)))
images=np.array(syms)
reps=np.flatnonzero(images.min(axis=0)==V)[1:]
assert len(reps)==5727
supports={}
for z,v in enumerate(packs(Y!=0)):
    if z: supports.setdefault(int(v),z)
small=np.array(sorted(supports,key=lambda t:(t.bit_count(),t))[:192],dtype=np.uint64)
with (work/"binary-kernels.txt").open("w") as f:
    for t in small: print(int(t),supports[int(t)],file=f)
good=np.ascontiguousarray([np.packbits(Y.T>=k,axis=1,bitorder="little").view("<u8")
                           for k in range(-1,3)])
assert good.shape==(4,63,512)

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <utility>
using namespace std;
using U=uint64_t;
constexpr U ALL=(U(1)<<63)-1;
constexpr unsigned P=65521;
int R[63][15],h[15][6],iv[P],allowed[4][63],A,B,nodes;
U hit[3][8][256],hm[15],ev[15],ov[15],S[16];
const U *od,*hi,*good;
const int32_t *dd,*dh;
const int8_t *Y;
U stat[16];
unordered_map<U,bool> memo;
unordered_set<U> knownZ,seen;
FILE *fk,*fc,*fu;
int pc(U t){return __builtin_popcountll(t);}
int first(U t){return __builtin_ctzll(t);}
extern "C" void init(const int8_t*r,const int32_t*hex,const int8_t*y,const U*o,const U*u,
 const int32_t*df,const int32_t*dg,const U*sm,const U*g,const char*kn,const char*ce,const char*un){
  Y=y;od=o;hi=u;dd=df;dh=dg;good=g;
  fk=fopen(kn,"w");fc=fopen(ce,"w");fu=fopen(un,"w");if(!fk||!fc||!fu)abort();
  for(int j=0;j<63;j++) for(int i=0;i<15;i++)R[j][i]=r[15*j+i];
  for(int i=0;i<15;i++)for(int k=0;k<6;k++){
    h[i][k]=hex[6*i+k];
    U w=U(1)<<h[i][k];hm[i]|=w;(k%2?ov[i]:ev[i])|=w;
  }
  for(int k=0;k<192;k++)for(int i=0;i<8;i++)for(int v=1;v<256;v++)
    if((sm[k]>>(8*i))&v)hit[k/64][i][v]|=U(1)<<(k%64);
  iv[1]=1;for(unsigned i=2;i<P;i++)iv[i]=P-unsigned(uint64_t(P/i)*iv[P%i]%P);
  for(int k=0;k<4;k++)for(int j=0;j<63;j++)for(int w=0;w<512;w++)
    allowed[k][j]+=pc(g[(k*63+j)*512+w]);
}
bool full(U t){
  if(pc(t)<15)return false;
  for(int k=0;k<3;k++){
    U v=0;
    for(int i=0;i<8;i++)v|=hit[k][i][(t>>(8*i))&255];
    if(~v)return false;
  }
  auto it=memo.find(t);if(it!=memo.end())return it->second;
  unsigned basis[15][15],piv=0;
  for(U tmp=t;tmp;tmp&=tmp-1){
    int j=first(tmp);
    unsigned w[15];for(int c=0;c<15;c++)w[c]=(R[j][c]+int(P))%P;
    for(int i=0;i<15;i++)if(w[i]){
      unsigned f=w[i];
      if(!(piv>>i&1)){
        piv|=1u<<i;
        for(int k=i+1;k<15;k++)basis[i][k]=w[k]*iv[f]%P;
        break;
      }
      for(int k=i+1;k<15;k++)if(basis[i][k]){
        unsigned v=w[k]+P-(f*basis[i][k])%P;
        w[k]=v>=P?v-P:v;
      }
    }
    if(piv==32767){memo[t]=true;return true;}
  }
  unsigned z[15]={};z[first(32767^piv)]=1;
  for(int i=14;i>=0;i--)if(piv>>i&1){
    U s=0;for(int k=i+1;k<15;k++)s+=U(basis[i][k])*z[k];
    z[i]=(P-s%P)%P;
  }
  U Z=0;
  for(int j=0;j<63;j++){
    int s=0;for(int i=0;i<15;i++)s+=R[j][i]*int(z[i]);
    if(s%int(P)==0)Z|=U(1)<<j;
  }
  if(t&~Z)abort();
  if(knownZ.insert(Z).second){
    fprintf(fk,"%llu",(unsigned long long)Z);
    for(auto x:z)fprintf(fk," %u",x);
    fputc('\n',fk);
  }
  memo[t]=false;return false;
}
// Existence of a full-rank superset of tight rows surviving local sign
// conditions. This test is invariant under negating the residue.
bool possible(U t,int diff){
  if(!seen.insert(t).second||!full(t))return false;
  int best=4,quality=-1;U opt[3]={};
  for(int i=0;i<15;i++){
    U w=t&hm[i];
    if(!(w&ev[i])||!(w&ov[i]))continue;
    U keep[3]={w&ev[i],w&ov[i],0};int n=2;
    if(!(diff>>i&1)){
      U paired=0;
      for(int k=0;k<3;k++){
        U pair=(U(1)<<h[i][k])|(U(1)<<h[i][k+3]);
        if((w&pair)==pair)paired|=pair;
      }
      if(paired==w)continue;
      if(paired)keep[n++]=paired;
    }
    U rm[3];int nr=0,m=7,s=0;
    for(int k=0;k<n;k++){
      bool sub=false;
      for(int l=0;l<n;l++)if(l!=k&&!(keep[k]&~keep[l]))sub=true;
      if(!sub){rm[nr++]=w^keep[k];int c=pc(w^keep[k]);m=min(m,c);s+=c;}
    }
    int q=30*m+s;
    if(nr<best||(nr==best&&q>quality)){best=nr;quality=q;copy(rm,rm+nr,opt);}
  }
  if(best==4)return true;
  for(int k=0;k<best;k++)if(possible(t^opt[k],diff))return true;
  return false;
}
int rr[63],ell[63],orig[63];
bool four(int* sol){
  pair<int,const U*> cs[63];int n=0;
  for(int j=0;j<63;j++){
    int q=(rr[j]-ell[j])/4;
    if(q< -1)continue;
    if(q>2)return false;
    int ct=allowed[q+1][j];
    if(!ct)return false;
    if(ct<32768)cs[n++]={ct,good+((q+1)*63+j)*512};
  }
  sort(cs,cs+n);
  int k=0;
  for(int w=0;w<512;w++){
    U v=~U(0);
    for(int j=0;j<n&&v;j++)v&=cs[j].second[w];
    while(v){
      sol[k++]=64*w+first(v);v&=v-1;
      if(k==4){
        for(int l=0;l<4;l++)for(int j=0;j<63;j++)
          if(4*int(Y[63*sol[l]+j])<rr[j]-ell[j])abort();
        return true;
      }
    }
  }
  return false;
}
void rec(FILE*f,char ty,U t,int *sol){
  fprintf(f,"%c %d %d %llu ",ty,A,B,(unsigned long long)t);
  for(int j=0;j<63;j++)fputc('0'+(ell[j]-orig[j])/4,f);
  if(sol)for(int k=0;k<4;k++)fprintf(f," %d",sol[k]);
  fputc('\n',f);
}
bool cover(U t){
  ++nodes;
  if(!full(t)){stat[8]++;rec(fc,'R',t,nullptr);return true;}
  int sol[4];
  if(four(sol)){stat[9]++;rec(fc,'F',t,sol);return true;}
  int best=-1000000,x=-1,y=-1;
  for(int i=0;i<15;i++)for(int k=0;k<6;k+=2)for(int l=0;l<6;l+=2){
    int u=h[i][k],v=h[i][(k+3)%6],w=h[i][l],z=h[i][(l+3)%6];
    int excess=ell[u]-ell[v]-ell[w]+ell[z];
    if(excess<=0)continue;
    if(excess%4)abort();
    // At least one of s_w and s_v exceeds its lower bound by >=4.
    if(ell[w]-orig[w]>=24||ell[v]-orig[v]>=24)continue;
    int score=100*((ell[w]==0)+(ell[v]==0))-2*(ell[w]+ell[v])+min(excess,20);
    if(score>best){best=score;x=w;y=v;}
  }
  if(x<0||nodes>1500){stat[10]++;rec(fu,'U',t,nullptr);return false;}
  for(int j:{x,y}){
    ell[j]+=4;bool ok=cover(t&~(U(1)<<j));ell[j]-=4;
    if(!ok)return false;
  }
  return true;
}
extern "C" void batch(int a,const int32_t*bs,int n){
  if(memo.size()>600000)memo.clear();
  U v=ALL^od[a];
  if(!full(v))return;
  stat[0]++;seen.clear();if(!possible(v,dd[a]))return;
  stat[1]++;
  for(int i=0;i<n;i++){
    int b=bs[i];stat[2]++;
    U t=v&~(hi[a]^od[b]);
    if(!full(t))continue;
    stat[3]++;seen.clear();
    if(!possible(t,dd[a]|(dh[a]^dd[b])))continue;
    stat[4]++;
    for(int s=0;s<2;s++){
      A=a;B=b^(s?a:0);nodes=0;
      for(int j=0;j<63;j++){
        rr[j]=int(Y[63*A+j])+2*int(Y[63*B+j]);
        ell[j]=orig[j]=((rr[j]%4)+4)%4;
        if((ell[j]==0)!=bool(t>>j&1))abort();
      }
      stat[5]++;
      if(cover(t))stat[6]++;else stat[7]++;
      stat[11]+=nodes;
    }
  }
}
extern "C" void counts(U*out){copy(stat,stat+16,out);fflush(fk);fflush(fc);fflush(fu);}
'''
(work/"s.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(work/"s.cpp"),"-o",str(work/"s.so")],check=True)
lib=C.CDLL(str(work/"s.so"))
p=C.c_void_p
lib.init.argtypes=[p]*9+[C.c_char_p]*3
lib.batch.argtypes=[C.c_int,p,C.c_int]
lib.counts.argtypes=[p]
ptr=lambda a:a.ctypes.data
kn,ce,un=[work/s for s in ("kernels.txt","cover.txt","unresolved.txt")]
lib.init(*(ptr(a) for a in (R,hx,Y,od,hi,do,dh,small,good)),*(str(f).encode() for f in (kn,ce,un)))
start=time.monotonic()
counts=np.zeros(16,dtype=np.uint64)
begin=0
for idx in range(begin,len(reps)):
    a=int(reps[idx])
    stab=images[images[:,a]==a]
    bs=np.flatnonzero((stab.min(axis=0)==V)&((stab^a).min(axis=0)>=V)).astype(np.int32)
    lib.batch(a,ptr(bs),len(bs))
    if (idx+1)%512==0:
        lib.counts(ptr(counts))
        print("reps",idx+1,"seconds",round(time.monotonic()-start,1),"counts",counts[:12].tolist(),flush=True)
    if time.monotonic()-start>235:break
lib.counts(ptr(counts))
print("range of parity rep indices:",begin,idx+1,"of",len(reps))
print("parity full, parity possible, lift orbits, lift full, lift possible, signed checks, certified, unresolved, rank leaves, four leaves, unresolved leaves, cover nodes:",counts[:12].tolist())
print("certificate files:",[(f.name,f.stat().st_size) for f in (kn,ce,un)])
for f in (ce,un):
    with f.open() as inp:
        print(f.name,"sample",list(itertools.islice((l.strip() for l in inp),8)))
```
