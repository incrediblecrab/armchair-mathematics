```python
import hashlib, itertools, shutil, subprocess, tempfile
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="hive7q4-", dir=".")).resolve()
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
F = np.array([rows[e] for e in edges],dtype=int)
R = F[:,[pts.index(p) for p in ip]]
hx = [[edges.index(edge(p,add(p,d))) for d in D] for p in ip]
assert R.shape==(63,15)
for a,b,c,d,e,f in hx:
    assert np.array_equal(F[a]-F[d],F[c]-F[f]) and np.array_equal(F[a]-F[d],F[e]-F[b])
perms = []
for pi in itertools.permutations(range(3)):
    v = [(*p,7-sum(p)) for p in ip]
    perms.append([ip.index((z[pi[0]],z[pi[1]])) for z in v])
def init(x):
    return "{"+",".join(init(y) if isinstance(y,list) else str(y) for y in x)+"}"
(work/"geom.h").write_text("constexpr int R[63][15]="+init(R.tolist())+
    ",h[15][6]="+init(hx)+",perm[6][15]="+init(perms)+";\n")
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include "geom.h"
using namespace std;
namespace {
using U=uint64_t;
constexpr U ALL=(U(1)<<63)-1;
constexpr int N=32768, P=65521;
int pc(U t){return __builtin_popcountll(t);}
int first(U t){return __builtin_ctzll(t);}
U bit(int i){return U(1)<<i;}
int8_t Y[N][63];
U od[N],hi[N],good[4][63][512],hit[3][8][256],hm[15],ev[15],ov[15];
int allowed[4][63],dd[N],dh[N],im[6][N],iv[P];
U st[13];
unordered_map<U,bool> memo;
unordered_set<U> knownZ,seen;
FILE *fk,*fc,*fu;
void setup(){
  fk=fopen("kernels","w");fc=fopen("cover","w");fu=fopen("unresolved","w");
  if(!fk||!fc||!fu)abort();
  for(int i=0;i<15;i++)for(int k=0;k<6;k++){
    U v=bit(h[i][k]);hm[i]|=v;(k%2?ov[i]:ev[i])|=v;
  }
  vector<pair<U,int>> supports;
  for(int z=0;z<N;z++){
    int i=z?first(z):0, pred=z&(z-1);U supp=0;
    for(int k=0;k<6;k++)if(z)im[k][z]=im[k][pred]|(1<<perm[k][i]);
    for(int j=0;j<63;j++){
      int y=Y[z][j]=z?Y[pred][j]+R[j][i]:0;
      if(y)supp|=bit(j);
      if((y+8)&1)od[z]|=bit(j);
      if((y+8)&2)hi[z]|=bit(j);
      for(int k=-1;k<=2;k++)if(y>=k){
        good[k+1][j][z/64]|=bit(z%64);allowed[k+1][j]++;
      }
    }
    if(z)supports.emplace_back(supp,z);
    for(int k=0;k<15;k++){
      int d=8+Y[z][h[k][0]]-Y[z][h[k][3]];
      if(d&1)dd[z]|=1<<k;
      if(d&2)dh[z]|=1<<k;
    }
  }
  sort(supports.begin(),supports.end(),[](auto a,auto b){
    int n=pc(a.first)-pc(b.first);return n?n<0:a<b;
  });
  vector<U> sm;
  for(auto [t,z]:supports){
    if(any_of(sm.begin(),sm.end(),[&](U u){return (t&u)==u;}))continue;
    int k=sm.size();sm.push_back(t);
    fprintf(fk,"B %llu %d\n",(unsigned long long)(ALL^t),z);
    for(int i=0;i<8;i++)for(int v=1;v<256;v++)
      if(((t>>(8*i))&v)!=0)hit[k/64][i][v]|=bit(k%64);
    if(sm.size()==192)break;
  }
  // Fill unused positions with constant hits: they are not kernel tests.
  for(int k=sm.size();k<192;k++)for(int v=0;v<256;v++)hit[k/64][0][v]|=bit(k%64);
  iv[1]=1;for(unsigned i=2;i<P;i++)iv[i]=P-unsigned(U(P/i)*iv[P%i]%P);
}
bool full(U t){
  if(pc(t)<15)return false;
  for(int k=0;k<3;k++){
    U v=0;for(int i=0;i<8;i++)v|=hit[k][i][(t>>(8*i))&255];
    if(~v)return false;
  }
  auto it=memo.find(t);if(it!=memo.end())return it->second;
  unsigned basis[15][15],piv=0;
  for(U tmp=t;tmp;tmp&=tmp-1){
    int j=first(tmp);
    unsigned w[15];for(int c=0;c<15;c++)w[c]=(R[j][c]+P)%P;
    for(int i=0;i<15;i++)if(w[i]){
      unsigned f=w[i];
      if(!(piv>>i&1)){
        piv|=1u<<i;
        for(int k=i+1;k<15;k++)basis[i][k]=(w[k]*iv[f])%P;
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
    if(s%P==0)Z|=bit(j);
  }
  if(t&~Z)abort();
  if(knownZ.insert(Z).second){
    fprintf(fk,"M %llu",(unsigned long long)Z);
    for(auto x:z)fprintf(fk," %u",x);
    fputc('\n',fk);
  }
  memo[t]=false;return false;
}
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
        U pair=bit(h[i][k])|bit(h[i][k+3]);if((w&pair)==pair)paired|=pair;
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
    if(!nr)abort();
    if(nr<best||(nr==best&&q>quality)){best=nr;quality=q;copy(rm,rm+nr,opt);}
  }
  if(best==4)return true;
  for(int k=0;k<best;k++)if(possible(t^opt[k],diff))return true;
  return false;
}
int A,B,nodes,rr[63],ell[63],orig[63];
bool four(int* sol){
  pair<int,int> cs[63];int n=0;
  for(int j=0;j<63;j++){
    int q=(rr[j]-ell[j])/4;
    if(q< -1)continue;
    if(q>2)return false;
    int ct=allowed[q+1][j];
    if(!ct)return false;
    if(ct<N)cs[n++]={ct,63*(q+1)+j};
  }
  sort(cs,cs+n);
  const U *csrow[63];
  for(int j=0;j<n;j++)csrow[j]=good[cs[j].second/63][cs[j].second%63];
  int k=0;
  for(int w=0;w<512;w++){
    U v=~U(0);for(int j=0;j<n&&v;j++)v&=csrow[j][w];
    while(v){
      sol[k++]=64*w+first(v);v&=v-1;
      if(k==4){
        for(int l=0;l<4;l++)for(int j=0;j<63;j++)
          if(4*int(Y[sol[l]][j])<rr[j]-ell[j])abort();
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
  if(!full(t)){st[8]++;rec(fc,'R',t,nullptr);return true;}
  int sol[4];
  if(four(sol)){st[9]++;rec(fc,'F',t,sol);return true;}
  int best=-1000000,x=-1,y=-1;
  for(int i=0;i<15;i++)for(int k=0;k<6;k+=2)for(int l=0;l<6;l+=2){
    int u=h[i][k],v=h[i][(k+3)%6],w=h[i][l],z=h[i][(l+3)%6];
    int excess=ell[u]-ell[v]-ell[w]+ell[z];
    if(excess<=0)continue;
    if(excess%4)abort();
    if(ell[w]-orig[w]>=24||ell[v]-orig[v]>=24)continue;
    int score=100*((ell[w]==0)+(ell[v]==0))-2*(ell[w]+ell[v])+min(excess,20);
    if(score>best){best=score;x=w;y=v;}
  }
  if(x<0||nodes>1500){st[10]++;rec(fu,'U',t,nullptr);return false;}
  for(int j:{x,y}){
    ell[j]+=4;bool ok=cover(t&~bit(j));ell[j]-=4;
    if(!ok)return false;
  }
  return true;
}
void batch(int a){
  if(memo.size()>500000)memo.clear();
  U v=ALL^od[a];
  if(!full(v))return;
  st[0]++;seen.clear();if(!possible(v,dd[a]))return;
  st[1]++;
  int stab[6],ns=0;
  for(int k=0;k<6;k++)if(im[k][a]==a)stab[ns++]=k;
  for(int b=0;b<N;b++){
    bool rep=true;
    for(int l=0;l<ns;l++){
      int g=im[stab[l]][b];
      if(g<b||(g^a)<b){rep=false;break;}
    }
    if(!rep)continue;
    st[2]++;
    U t=v&~(hi[a]^od[b]);
    if(!full(t))continue;
    st[3]++;seen.clear();
    if(!possible(t,dd[a]|(dh[a]^dd[b])))continue;
    st[4]++;
    for(int s=0;s<2;s++){
      A=a;B=b^(s?a:0);nodes=0;
      for(int j=0;j<63;j++){
        rr[j]=int(Y[A][j])+2*int(Y[B][j]);
        ell[j]=orig[j]=((rr[j]%4)+4)%4;
        if((ell[j]==0)!=bool(t>>j&1))abort();
      }
      st[5]++;
      if(cover(t))st[6]++;else st[7]++;
      st[11]+=nodes;
    }
  }
}
}
int main(int argc,char**argv){
  setvbuf(stdout,nullptr,_IOLBF,0);
  setup();
  vector<int> reps;
  for(int a=1;a<N;a++){
    bool ok=true;for(int k=0;k<6;k++)if(im[k][a]<a)ok=false;
    if(ok)reps.push_back(a);
  }
  if(reps.size()!=5727)abort();
  int lo=argc>1?atoi(argv[1]):0,idx=lo;
  auto start=chrono::steady_clock::now();
  auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
  printf("geometry initialized, %zu parity representatives\n",reps.size());
  for(;idx<(int)reps.size();){
    batch(reps[idx++]);
    if(idx%512==0||idx==lo+1)printf("reps %d  seconds %.2f  lift orbits %llu  balanced %llu  unresolved %llu\n",
      idx,elapsed(),(unsigned long long)st[2],(unsigned long long)st[4],(unsigned long long)st[7]);
    if(elapsed()>247)break;
  }
  printf("range [%d,%d), seconds %.2f\n",lo,idx,elapsed());
  printf("parity full/possible; lift orbits/full/possible; signed/closed/open; rank/four/open leaves; cover nodes:\n");
  for(int i=0;i<12;i++)printf("%llu ",(unsigned long long)st[i]);
  puts("");
  fclose(fc);fclose(fu);fclose(fk);
}
'''
(work/"search.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-march=native","search.cpp","-o","search"],cwd=work,check=True)
run = subprocess.run([str(work/"search"),"0"],cwd=work)
print("standalone process exit:",run.returncode,flush=True)
def bits(z): return np.array([(int(z)>>i)&1 for i in range(15)],dtype=int)
for name in ("kernels","cover","unresolved"):
    path=work/name
    if not path.exists(): continue
    with path.open("rb") as f:
        print(name,"bytes",path.stat().st_size,"sha256",hashlib.file_digest(f,"sha256").hexdigest())
    if name=="kernels": continue
    with path.open() as f:
        sample=list(itertools.islice((s.strip() for s in f),4))
    print("sample",sample)
    for line in sample:
        ty,a,b,t,offset,*sol=line.split()
        rr=R@(bits(a)+2*bits(b))
        ell=rr%4+4*np.array(list(offset),dtype=int)
        assert int(t)==sum(1<<j for j in range(63) if ell[j]==0)
        if ty=="F":
            assert len(set(sol))==4 and all(np.all(4*(R@bits(z))>=rr-ell) for z in sol)
```

