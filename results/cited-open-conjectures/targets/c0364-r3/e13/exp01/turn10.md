```python
import itertools, hashlib, shutil, subprocess, tempfile
from pathlib import Path

V = [(i,j) for i in range(9) for j in range(9-i)]
I = [p for p in V if min(*p,8-sum(p))>0]
bar = [(i-1,j-1,7-i-j) for i,j in I]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p):
    return {(p[0]+a,p[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A = [[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
Q = []
for i,j in I:
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
QA = [[A[e[0]][j]-A[e[1]][j] for j in range(21)] for e in Q]
assert all(all(A[e[2*t]][j]-A[e[2*t+1]][j]==q[j] for t in (1,2) for j in range(21))
           for e,q in zip(Q,QA))
core = [j for j,b in enumerate(bar) if max(b)<4]
J = [j for j,b in enumerate(bar) if b[0]>=3]
tip = [j for j,b in enumerate(bar) if b[0]>=4]
touch = [i for i in range(84) if any(A[i][j] for j in J)]
K = sorted({j for i in touch for j,c in enumerate(A[i]) if c})
other = [j for j in K if j not in tip]
rr = [i for i in range(84) if all(not a or j in K for j,a in enumerate(A[i]))]
sites = [j for j,e in enumerate(Q) if set(rr)&set(e)]
assert len(rr)<64 and len(J)==6 and len(other)==10
def rotp(p,t):
    b=(*p,8-sum(p))
    return (b[t],b[(t+1)%3])
rmap = [[E.index(tuple(sorted(rotp(p,t) for p in E[i]))) for i in rr] for t in range(3)]
rot = [[I.index(rotp(p,t)) for p in I] for t in range(3)]
grp = [[core.index(rot[t][j]) for j in other] for t in range(3)]
G = [[bar.index(tuple(b[l] for l in p)) for b in bar] for p in itertools.permutations(range(3))]
qknown = [all(not a or j in K for j,a in enumerate(QA[v])) for v in sites]
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(int(t)) for t in x)+'}'

# Exact conditional corner information, not just a pass/fail table. In
# every feasible full-rank global tight set, all six corner columns have
# rank six. A coloop of the eligible restricted rows is therefore tight.
# Recompute the coloops after propagating the common opposite-pair sign,
# and certify consequences separately in its alternative sign branches.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;using Z=long long;
constexpr int NR=@NR@,NS=@NS@;constexpr U ALL=(U(1)<<NR)-1;
int mat[NR][6]=@MAT@,res[NR][13]=@RES@,qr[NS][13]=@QR@,ed[NS][6]=@ED@;
int rmap[3][NR]=@RMAP@,grp[3][10]=@GRP@,G[6][21]=@G@,core[12]=@CORE@;
int pw[14],negcode[59049],iv[127],wt[27];U relevant,evenm[NS],oddm[NS],allsite[NS];
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
struct Result{U z=0,f=0;};
struct Rcache{U key=0;U f=0;int status=0;} rc[1<<17];
Z rcalls=0,nodes=0;
// All 6-square minors have magnitude <=2^6<127. A pivot row which
// belongs to no fundamental circuit mod 127 is a real coloop: deletion
// has modular rank <6, hence also rational rank <6 by the same bound.
bool coloops(U z,U &f){
 z&=relevant;
 U h=z*0x9e3779b97f4a7c15ull;auto &c=rc[(h^(h>>27))&((1<<17)-1)];
 if(c.status&&c.key==z){f=c.f;return c.status>0;}
 rcalls++;int b[6][12]={},at[6]={},rk=0;unsigned movable=0;
 for(U s=z;s;s&=s-1){
  int i=__builtin_ctzll(s),x[12]={};
  for(int j=0;j<6;j++)x[j]=(mat[i][j]+127)%127;
  bool dep=true;
  for(int j=0;j<6;j++)if(x[j]){
   if(!b[j][j]){
    at[j]=i;x[6+j]=1;int k=iv[x[j]];
    for(int l=j;l<12;l++)b[j][l]=x[l]*k%127;
    dep=false;rk++;break;
   }
   int k=127-x[j];for(int l=j;l<12;l++)x[l]=(x[l]+k*b[j][l])%127;
  }
  if(dep){for(int j=0;j<6;j++)if(x[j+6])movable|=1u<<j;}
  if(rk==6&&movable==63)break;
 }
 f=0;if(rk==6)for(int j=0;j<6;j++)if(!(movable>>j&1))f|=U(1)<<at[j];
 c={z,f,rk==6?1:-1};return rk==6;
}
int neg(int a,int k){int n=0;for(int j=0;j<k;j++){int d=a/pw[j]%3;n+=pw[j]*(d?3-d:0);}return n;}
int alternatives(int j,U z,U f,bool charged,Result out[3]){
 U a=z&evenm[j],b=z&oddm[j],ff=f&allsite[j];int n=0;
 if(!(ff&a))out[n++]={z&~a,f};
 if(!(ff&b))out[n++]={z&~b,f};
 if(!charged){
  U u=z,v=f;
  for(int t=0;t<6;t+=2){
   int p=ed[j][t],m=ed[j][t+1];if(p<0||m<0)continue;
   U pair=(U(1)<<p)|(U(1)<<m);
   if((pair&z)!=pair)u&=~pair;
   if(pair&f)v|=pair;
  }
  if(!(v&~u))out[n++]={u,v};
 }
 return n;
}
bool basepass(U z,unsigned ch){
 U f;if(!coloops(z,f))return false;
 int t=-1,best=0;
 for(unsigned a=ch;a;a&=a-1){
  int j=__builtin_ctz(a),p=__builtin_popcountll(z&evenm[j]),m=__builtin_popcountll(z&oddm[j]);
  if(p&&m&&8*min(p,m)+p+m>best){t=j;best=8*min(p,m)+p+m;}
 }
 if(t<0)return true;
 return basepass(z&~evenm[t],ch^(1u<<t))||basepass(z&~oddm[t],ch^(1u<<t));
}
Result solve(U z,U f,unsigned ch,unsigned active,int depth){
 nodes++;
 for(;;){
  U oldz=z,oldf=f,g=0;
  if((f&~z)||!coloops(z,g))return {};
  f|=g;
  for(int j=0;j<NS;j++)if(f&allsite[j]){
   Result a[3];int n=alternatives(j,z,f,(ch>>j)&1,a);
   if(!n)return {};
   U u=0,v=ALL;for(int t=0;t<n;t++){u|=a[t].z;v&=a[t].f;}
   z=u;f=v;
  }
  if(oldz==z&&oldf==f)break;
 }
 if(!depth)return {z,f};
 int bj=-1,best=0,bn=0;Result br[3];
 for(unsigned a=active;a;a&=a-1){
  int j=__builtin_ctz(a);Result q[3];int n=alternatives(j,z,f,(ch>>j)&1,q);
  if(!n)return {};
  int mn=100,sum=0;
  for(int t=0;t<n;t++){int gain=__builtin_popcountll(z^q[t].z)+__builtin_popcountll(f^q[t].f);
   mn=min(mn,gain);sum+=gain;}
  if(mn&&16*mn+sum>best){best=16*mn+sum;bj=j;bn=n;copy(q,q+n,br);}
 }
 if(bj<0)return {z,f};
 U u=0,v=ALL;bool ok=false;
 for(int t=0;t<bn;t++){
  Result x=solve(br[t].z,br[t].f,ch,active^(1u<<bj),depth-1);
  if(x.z){ok=true;u|=x.z;v&=x.f;}
 }
 return ok?Result{u,v}:Result{};
}
struct B{U a=0,b=0;void set(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}};
struct Rule{B bad,force;};
bool compat(const Rule&x,const Rule&y){
 return !(x.bad.a&y.force.a)&&!(x.bad.b&y.force.b)&&!(y.bad.a&x.force.a)&&!(y.bad.b&x.force.b);
}
unsigned perm(unsigned s,int g){unsigned u=0;while(s){int j=__builtin_ctz(s);s&=s-1;u|=1u<<G[g][j];}return u;}
int main(int argc,char**argv){
 pw[0]=1;for(int i=1;i<=13;i++)pw[i]=3*pw[i-1];
 for(int i=1;i<127;i++)for(int j=1;j<127;j++)if(i*j%127==1)iv[i]=j;
 for(int i=0;i<NR;i++)for(int j=0;j<6;j++)if(mat[i][j])relevant|=U(1)<<i;
 for(int j=0;j<NS;j++)for(int k=0;k<6;k++)if(ed[j][k]>=0){
  (k&1?oddm[j]:evenm[j])|=U(1)<<ed[j][k];allsite[j]|=U(1)<<ed[j][k];
 }
 vector<Result> table(pw[13]);int tl[27][NR+NS]={};
 for(int h=0;h<27;h++)for(int j=0;j<3;j++){
  int x=h/pw[j]%3;wt[h]+=x!=0;
  for(int i=0;i<NR+NS;i++)tl[h][i]+=(i<NR?res[i][10+j]:qr[i-NR][10+j])*x;
 }
 Z ok=0,forces=0,strict=0;
 for(int c=0;c<59049;c++){
  int nc=negcode[c]=neg(c,10),b[NR+NS]={};
  for(int j=0;j<10;j++)for(int i=0;i<NR+NS;i++)
   b[i]+=(i<NR?res[i][j]:qr[i-NR][j])*(c/pw[j]%3);
  for(int h=0;h<27;h++){
   int id=c*27+h,other=nc*27+neg(h,3);
   U z=0;unsigned ch=0;
   for(int i=0;i<NR;i++)if((b[i]+tl[h][i])%3==0)z|=U(1)<<i;
   for(int i=0;i<NS;i++)if((b[NR+i]+tl[h][NR+i])%3)ch|=1u<<i;
   Result x;
   if(other<id)x=table[other];
   else if(basepass(z,ch))x=solve(z,0,ch,(1u<<NS)-1,3);
   if((x.z&~z)||(x.f&~x.z))abort();
   table[id]=x;
   if(x.z){ok++;forces+=__builtin_popcountll(x.f);strict+=__builtin_popcountll(z^x.z);}
  }
 }
 if(!table[0].z||ok>828571)abort();
 printf("conditional corner atlas %lld/1594323 accepted; forced tight incidences %lld, additional strict incidences %lld, rank cache misses %lld, branch nodes %lld elapsed %.2f\n",
        ok,forces,strict,rcalls,nodes,sec());fflush(stdout);
 FILE*fp=fopen(argv[1],"wb");if(!fp)return 1;
 if(fwrite(table.data(),sizeof(Result),table.size(),fp)!=table.size()||fclose(fp))return 2;
 Z hist[22]={},plain=0,contexts=0;unsigned bywt[4]={};
 for(int h=0;h<27;h++)bywt[wt[h]]|=1u<<h;
 for(int c=0;c<pw[12];c++){
  unsigned S=0,T=0;int d[12],w=0;
  for(int j=0;j<12;j++){d[j]=c/pw[j]%3;if(d[j]){w++;S|=1u<<core[j];if(d[j]==2)T|=1u<<core[j];}}
  int st=0;bool canonical=true;
  for(int g=0;g<6&&canonical;g++){
   unsigned x=perm(S,g),y=perm(T,g);
   for(unsigned v:{y,x^y}){
    if(x<S||(x==S&&v<T)){canonical=false;break;}
    if(x==S&&v==T)st++;
   }
  }
  if(!canonical)continue;
  int mul=12/st;contexts++;
  Rule rule[3][27];unsigned opt[3]={};
  for(int t=0;t<3;t++){
   int id=0;for(int j=0;j<10;j++)id+=pw[j]*d[grp[t][j]];
   for(int h=0;h<27;h++){auto x=table[27*id+h];if(!x.z)continue;
    opt[t]|=1u<<h;
    for(U a=ALL^x.z;a;a&=a-1)rule[t][h].bad.set(rmap[t][__builtin_ctzll(a)]);
    for(U a=x.f;a;a&=a-1)rule[t][h].force.set(rmap[t][__builtin_ctzll(a)]);
   }
  }
  plain+=Z(mul)*__builtin_popcount(opt[0])*__builtin_popcount(opt[1])*__builtin_popcount(opt[2]);
  unsigned to2[2][27]={};
  for(int t=0;t<2;t++)for(unsigned a=opt[t];a;a&=a-1){
   int u=__builtin_ctz(a);
   for(unsigned b=opt[2];b;b&=b-1){int v=__builtin_ctz(b);
    if(compat(rule[t][u],rule[2][v]))to2[t][u]|=1u<<v;}
  }
  for(unsigned a=opt[0];a;a&=a-1)for(unsigned b=opt[1];b;b&=b-1){
   int u=__builtin_ctz(a),v=__builtin_ctz(b);
   if(!compat(rule[0][u],rule[1][v]))continue;
   unsigned s=to2[0][u]&to2[1][v];
   for(int k=0;k<4;k++)hist[w+wt[u]+wt[v]+k]+=mul*__builtin_popcount(s&bywt[k]);
  }
 }
 Z total=0;for(Z n:hist)total+=n;
 printf("all 3^21 oriented masks: %lld after separate corner tests, %lld after sharing forced/strict rows, including zero; canonical cores %lld\n",plain,total,contexts);
 printf("jointly admissible by support:");for(Z n:hist)printf(" %lld",n);puts("");
}
'''
vals={
    'NR':len(rr),'NS':len(sites),'MAT':[[A[i][j] for j in J] for i in rr],
    'RES':[[A[i][j] for j in other+tip] for i in rr],
    'QR':[[QA[v][j] if known else 0 for j in other+tip] for v,known in zip(sites,qknown)],
    'ED':[[rr.index(i) if i in rr else -1 for i in Q[v]] for v in sites],
    'RMAP':rmap,'GRP':grp,'G':G,'CORE':core
}
for key,val in vals.items():
    src=src.replace('@'+key+'@',init(val) if isinstance(val,list) else str(val))
work=Path(tempfile.mkdtemp(prefix='hive_corner_atlas_'))
source=work/'atlas.cc'
source.write_text(src)
exe=work/'atlas'
atlas=work/'table.bin'
cc=shutil.which('g++') or shutil.which('clang++')
b=subprocess.run([cc,'-std=c++17','-O3','-march=native',str(source),'-o',str(exe)],
                 text=True,capture_output=True,timeout=35)
if b.returncode:
    print(b.stderr[:3000])
else:
    subprocess.run([str(exe),str(atlas)],check=True,timeout=248)
    print("atlas checkpoint",work,"table sha256",hashlib.sha256(atlas.read_bytes()).hexdigest(),
          "local rows",rr,"previous verifier available",
          Path('/tmp/rank8_thirds_fkg4eeb6/verifier.cc').is_file(),flush=True)
```
