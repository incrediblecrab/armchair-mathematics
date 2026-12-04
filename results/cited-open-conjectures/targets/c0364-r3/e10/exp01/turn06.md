```python
import gzip, hashlib, itertools, shutil, subprocess, tempfile
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="q4-disjoint-", dir=".")).resolve()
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
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
U st[16];
unordered_map<U,bool> memo;
unordered_set<U> seen;
FILE *fc,*fu;
void setup(){
  fc=fopen("certs","w");fu=fopen("unresolved","w");if(!fc||!fu)abort();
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
    for(int i=0;i<8;i++)for(int v=1;v<256;v++)
      if(((t>>(8*i))&v)!=0)hit[k/64][i][v]|=bit(k%64);
    if(sm.size()==192)break;
  }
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
    if(nr<best||(nr==best&&q>quality)){best=nr;quality=q;copy(rm,rm+nr,opt);}
  }
  if(best==4)return true;
  for(int k=0;k<best;k++)if(possible(t^opt[k],diff))return true;
  return false;
}
using L=array<int,63>;
int A,B,nodes,diff4;L rr,orig;
bool four(const L& ell,int* sol){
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
void rec(FILE*f,char ty,U t,U lock,const L& ell,int *sol=nullptr){
  fprintf(f,"%c %d %d %llu %llu ",ty,A,B,(unsigned long long)t,(unsigned long long)lock);
  for(int j=0;j<63;j++)fprintf(f,"%s%d",j?",":"",(ell[j]-orig[j])/4);
  if(sol)for(int k=0;k<4;k++)fprintf(f," %d",sol[k]);
  fputc('\n',f);
}
// A set lock bit is an equality: the actual slack equals ell on that row.
bool cover(L ell,U t,U lock,int depth){
  ++nodes;
  int sol[4],x=-1,y=-1,ex=0;
  for(int pass=0;;pass++){
    if(!full(t)){st[8]++;rec(fc,'R',t,lock,ell);return true;}
    if(four(ell,sol)){st[9]++;rec(fc,'F',t,lock,ell,sol);return true;}
    seen.clear();
    if(!possible(t,diff4)){st[10]++;rec(fc,'P',t,lock,ell);return true;}
    int best=-1000000;x=y=-1;ex=0;
    bool change=false;
    for(int i=0;i<15&&!change;i++)for(int k=0;k<6&&!change;k+=2)for(int l=0;l<6;l+=2){
      int u=h[i][k],v=h[i][(k+3)%6],w=h[i][l],z=h[i][(l+3)%6];
      int excess=ell[u]+ell[z]-ell[v]-ell[w];
      if(excess<=0)continue;
      if(excess%4)abort();
      U vw=bit(v)|bit(w);
      if((lock&vw)==vw){st[11]++;rec(fc,'C',t,lock,ell);return true;}
      if(lock&vw){
        int j=(lock&bit(v))?w:v;
        if(pass>=50||ell[j]+excess>30000){st[12]++;rec(fu,'I',t,lock,ell);return false;}
        ell[j]+=excess;t&=~bit(j);change=true;break;
      }
      int score=100*((ell[w]==0)+(ell[v]==0))-2*(ell[w]+ell[v])+min(excess,20);
      if(score>best){
        best=score;x=w;y=v;ex=excess;
        if(ell[x]>ell[y])swap(x,y);
      }
    }
    if(!change)break;
  }
  if(x<0||nodes>10000||depth>80){
    st[12]++;rec(fu,x<0?'E':'N',t,lock,ell);return false;
  }
  L right=ell;right[y]+=ex;
  if(!cover(right,t&~bit(y),lock|bit(x),depth+1))return false;
  ell[x]+=4;
  return cover(ell,t&~bit(x),lock,depth+1);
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
    diff4=dd[a]|(dh[a]^dd[b]);
    if(!possible(t,diff4))continue;
    st[4]++;
    for(int s=0;s<2;s++){
      A=a;B=b^(s?a:0);nodes=0;
      for(int j=0;j<63;j++){
        rr[j]=int(Y[A][j])+2*int(Y[B][j]);
        orig[j]=((rr[j]%4)+4)%4;
        if((orig[j]==0)!=bool(t>>j&1))abort();
      }
      st[5]++;
      if(cover(orig,t,0,0))st[6]++;else st[7]++;
      st[13]+=nodes;
    }
  }
}
}
int main(){
  setup();
  int reps=0;
  for(int a=1;a<N;a++){
    bool ok=true;for(int k=0;k<6;k++)if(im[k][a]<a)ok=false;
    if(ok){batch(a);reps++;}
  }
  if(reps!=5727)abort();
  printf("parity full/possible; lift orbits/full/possible; signed/closed/open; rank/four/sign/contradiction/open leaves; cover nodes:\n");
  for(int i=0;i<14;i++)printf("%llu ",(unsigned long long)st[i]);
  puts("");
  fclose(fc);fclose(fu);
}
'''
(work/"search.cpp").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-march=native","search.cpp","-o","search"],cwd=work,check=True)
subprocess.run([str(work/"search")],cwd=work,check=True)
def bits(z): return np.array([(int(z)>>i)&1 for i in range(15)],dtype=int)
def decode(line):
    typ,a,b,t,lock,offs,*sol=line.split()
    rr=R@(bits(a)+2*bits(b))
    ell=rr%4+4*np.array(offs.split(","),dtype=int)
    assert int(t)==sum(1<<j for j in range(63) if ell[j]==0)
    return typ,int(a),int(b),int(lock),rr,ell,sol
eq=[(a,d,c,f) for a,b,c,d,e,f in hx]+[(a,d,e,b) for a,b,c,d,e,f in hx]
openlines=(work/"unresolved").read_text().splitlines()
print("all open signed masks (type, a, b):",[tuple(s.split()[:3]) for s in openlines])
for line in openlines[:3]:
    typ,a,b,lock,rr,ell,sol=decode(line)
    print("open sample:",line,"balanced:",all(ell[i]-ell[j]==ell[k]-ell[l] for i,j,k,l in eq))
seen=set()
with (work/"certs").open() as f:
    for line in f:
        typ=line[0]
        if typ in seen:continue
        seen.add(typ)
        typ,a,b,lock,rr,ell,sol=decode(line)
        if typ=="F":
            assert len(set(sol))==4 and all(np.all(4*(R@bits(z))>=rr-ell) for z in sol)
        print("sample leaf",line.strip())
for nm in ("certs","unresolved"):
    with (work/nm).open("rb") as f:
        print(nm,"bytes",(work/nm).stat().st_size,"sha256",hashlib.file_digest(f,"sha256").hexdigest())
```
