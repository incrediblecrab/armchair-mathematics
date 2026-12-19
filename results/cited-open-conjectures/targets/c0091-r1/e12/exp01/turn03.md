```python
import itertools as I, time, subprocess, tempfile
from functools import lru_cache
from collections import Counter
from pathlib import Path

P = tuple(I.permutations(range(5)))
ends = ((0,2),(0,3),(1,2),(1,3),(2,3))
sg = [tuple(ends.index(tuple(sorted((s[a],s[b])))) for a,b in ends)
      for s in ((1,0,2,3),(0,1,3,2))]

@lru_cache(None)
def dih(n):
    return tuple({tuple((i+d*j)%n for j in range(n)) for i in range(n) for d in (-1,1)})

@lru_cache(None)
def words(n):
    seen=set(); out=[]
    for k in range(min(n,5)+1):
        for a in I.combinations(range(n),k):
            w=tuple(int(j in a) for j in range(n))
            if w not in seen:
                orbit={tuple(w[j] for j in d) for d in dih(n)}
                seen.update(orbit); out.append(min(orbit))
    return sorted(out)

def shapes(n=17,k=5,lo=()):
    if n==0:
        if k==0: yield ()
        return
    for t in range(max(3,len(lo)),n+1):
        if 0<n-t<3: continue
        for w in words(t):
            if t==len(lo) and w<lo: continue
            if 0<=k-sum(w)<=n-t:
                for tail in shapes(n-t,k-sum(w),w): yield (w,)+tail

@lru_cache(None)
def reps(gs):
    remaining=set(P); out=[]
    for p in P:
        if p not in remaining: continue
        out.append(p); remaining.remove(p); stack=[p]
        while stack:
            x=stack.pop()
            for y in ([tuple(x[j] for j in g) for g in gs]+
                      [tuple(g[j] for j in x) for g in sg]):
                if y in remaining: remaining.remove(y); stack.append(y)
    return tuple(out)

def orders(ws):
    off=0; gs=set(); ident=tuple(range(5))
    for ix,w in enumerate(ws):
        a=[i for i,f in enumerate(w) if f]; k=len(a)
        for d in dih(len(w)):
            if all(w[j]==w[d[j]] for j in range(len(w))):
                g=list(ident)
                for j,i in enumerate(a): g[off+j]=off+a.index(d[i])
                gs.add(tuple(g))
        if ix and ws[ix-1]==w and k:
            g=list(ident)
            g[off-k:off],g[off:off+k]=g[off:off+k],g[off-k:off]
            gs.add(tuple(g))
        off+=k
    return reps(tuple(sorted(gs-{ident})))

ss=sorted(shapes(),key=lambda s:(-len(s),tuple(map(len,s)),s))
ps=reps(())
assert (len(ss),len(ps))==(1990,30)
geom=[]
for s in ss:
    mark=[]; free=[]; nbr=[]; start=9
    for w in s:
        for i,b in enumerate(w):
            (mark if b else free).append(start+i)
            nbr.extend((start+(i-1)%len(w),start+(i+1)%len(w)))
        start+=len(w)
    geom.append([sum(1<<ps.index(p) for p in orders(s)),*mark,*free,*nbr])
assert sum(z[0].bit_count() for z in geom)==32679

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using U=uint32_t;using L=long long;using C=array<int,26>;using D=array<unsigned char,26>;
int lb(U x){return __builtin_ctz(x);} int pc(U x){return __builtin_popcount(x);}
bool two(int a,int b,int c){return (a==b)+(b==c)+(a==c)==1;}
int ends[5][2]={{0,2},{0,3},{1,2},{1,3},{2,3}};
int perm[30][5],dig[4][4];bool accept[248832];U masks[248832];uint16_t gac[65536];
void tables(){
    int h=0;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)dig[a][b]=h++;
    for(int i=0;i<262144;i++){
        int c[9];for(int j=0;j<9;j++)c[j]=(i>>(2*j))&3;
        if(c[0]==c[1]||!two(c[1],c[4],c[5])||!two(c[0],c[6],c[7])||
           !two(c[4],c[6],c[8])||!two(c[5],c[7],c[8]))continue;
        int ds[5][4];bool ok=true;
        for(int j=0;j<5;j++){
            int a=c[ends[j][0]],b=c[ends[j][1]],s=c[4+j],n=0;
            if(a==s||b==s){ok=false;break;}
            for(int x=0;x<4;x++)if(x!=s&&two(a,b,x))
                for(int y=0;y<4;y++)if(y!=x&&y!=s)ds[j][n++]=dig[x][y];
            assert(n==4);
        }
        if(ok)for(int t=0;t<1024;t++){
            int z=0;for(int j=0;j<5;j++)z=12*z+ds[j][(t>>(2*j))&3];accept[z]=true;
        }
    }
    for(int z=0;z<248832;z++){
        int d[5],r=z;for(int j=4;j>=0;j--){d[j]=r%12;r/=12;}
        for(int p=0;p<30;p++){
            int x[5];for(int j=0;j<5;j++)x[perm[p][j]]=d[j];
            int i=0;for(int a:x)i=12*i+a;if(accept[i])masks[z]|=1u<<p;
        }
    }
    for(int i=0;i<65536;i++){
        int c[4];bool done=false;
        for(int j=0;j<4;j++){
            int d=(i>>(4*j))&15;
            if(!d){done=true;break;}
            if(d&(d-1)){
                int b=(d&-d)<<(4*j),r=(d&(d-1))<<(4*j);
                gac[i]=gac[i-b]|gac[i-r];done=true;break;
            }
            c[j]=lb(d);
        }
        if(!done&&c[0]!=c[1]&&c[0]!=c[2]&&c[0]!=c[3]&&two(c[1],c[2],c[3]))gac[i]=i;
    }
}
int markv[5],fr[12],cn[26][2],N[26][3],deg[26];U incident[26],orderMask;
void edge(int a,int b){assert(deg[a]<3&&deg[b]<3);N[a][deg[a]++]=b;N[b][deg[b]++]=a;}
bool check(const C &c){
    for(int v=0;v<26;v++){
        for(int u:N[v])if(c[u]==c[v])return false;
        if(!two(c[N[v][0]],c[N[v][1]],c[N[v][2]]))return false;
    }return true;
}
bool four(D d,U pending,C &c){
    while(pending){
        int v=lb(pending);pending&=pending-1;const int *n=N[v];
        int s=d[v]+(d[n[0]]<<4)+(d[n[1]]<<8)+(d[n[2]]<<12),t=gac[s];
        if(!t)return false;
        if(t!=s){
            for(int j=0;j<4;j++,t>>=4){
                int u=j?n[j-1]:v;if(d[u]!=(t&15)){d[u]=t&15;pending|=incident[u];}
            }
            pending&=~(1u<<v);
        }
    }
    int x=-1,k=5;
    for(int i=0;i<26;i++)if(pc(d[i])>1&&pc(d[i])<k){k=pc(d[i]);x=i;if(k==2)break;}
    if(x<0){for(int i=0;i<26;i++)c[i]=lb(d[i]);return true;}
    for(int b=d[x];b;b&=b-1){d[x]=b&-b;if(four(d,incident[x],c))return true;}
    return false;
}
L nodes[27];
bool fresh(C &c,int k,int dp,int K){
    nodes[dp]++;if(dp==26)return true;
    int x=-1,sz=99,score=-1;U opts=0;
    for(int v=0;v<26;v++)if(c[v]<0){
        U o=(1u<<min(K,k+1))-1;int sc=0;
        for(int u:N[v]){
            if(c[u]>=0){o&=~(1u<<c[u]);sc+=2;}
            int cs[2],j=0;for(int w:N[u])if(w!=v)cs[j++]=c[w];
            int a=cs[0],b=cs[1];
            if(a>=0&&b>=0){
                if(a==b)o&=~(1u<<a);else o&=(1u<<a)|(1u<<b);sc+=4;
            }else if(a>=0||b>=0)sc++;
        }
        if(!o)return false;
        if(pc(o)<sz||(pc(o)==sz&&sc>score)){x=v;sz=pc(o);score=sc;opts=o;}
    }
    for(;opts;opts&=opts-1){int a=lb(opts);c[x]=a;if(fresh(c,max(k,a+1),dp+1,K))return true;}
    c[x]=-1;return false;
}
constexpr int NM=10395;unsigned char mat[NM][12],cur[12];
U todo[NM],legal[12],okmate[12];
int steps[13]={1,0,1,0,3,0,15,0,105,0,945,0,10395};
struct UF{
    int p[26];UF(){for(int i=0;i<26;i++)p[i]=i;}
    int root(int i)const{while(p[i]!=i)i=p[i];return i;}
    void link(int i,int j){p[root(i)]=root(j);}
};
int group0[12];L nmatch,calls,fails,unc;
void initm(U left,int id,int d,UF f){
    if(!left){
        for(int i:group0)if(f.root(i)!=f.root(0))return;
        todo[id]=orderMask;memcpy(mat[id],cur,12);nmatch++;return;
    }
    int u=lb(left);U r=left&(left-1);int mult=steps[pc(r)-1];
    for(U bs=r&legal[u];bs;bs&=bs-1){
        int v=lb(bs);U b=1u<<v;auto h=f;h.link(group0[u],group0[v]);cur[d]=u;cur[d+1]=v;
        initm(r^b,id+mult*pc(r&(b-1)),d+2,h);
    }
}
void cut(U left,int id,U mask){
    if(!left){todo[id]&=~mask;return;}
    int u=lb(left);U r=left&(left-1);int mult=steps[pc(r)-1];
    for(U bs=r&okmate[u];bs;bs&=bs-1){
        int v=lb(bs);U b=1u<<v;cut(r^b,id+mult*pc(r&(b-1)),mask);
    }
}
void graph(int id,int p){
    memset(deg,0,sizeof deg);edge(0,1);
    for(int j=0;j<5;j++){edge(ends[j][0],4+j);edge(ends[j][1],4+j);edge(markv[j],4+perm[p][j]);}
    for(int v=9;v<26;v++)edge(v,cn[v][1]);
    for(int j=0;j<12;j+=2)edge(fr[mat[id][j]],fr[mat[id][j+1]]);
    for(int i=0;i<26;i++){assert(deg[i]==3);incident[i]=1u<<i;for(int u:N[i])incident[i]|=1u<<u;}
}
void work(int si){
    memset(todo,0,sizeof todo);memset(legal,0,sizeof legal);UF f;
    for(int v=9;v<26;v++)f.link(v,cn[v][1]);
    for(int v:markv)f.link(0,v);
    for(int i=0;i<12;i++){
        int v=fr[i];group0[i]=f.root(v);
        for(int j=0;j<12;j++)if(fr[j]!=v&&fr[j]!=cn[v][0]&&fr[j]!=cn[v][1])legal[i]|=1u<<j;
    }
    nmatch=calls=fails=unc=0;initm(4095,0,0,f);
    for(int id=0;id<NM;id++)while(todo[id]){
        int p=lb(todo[id]);graph(id,p);C c;D d;d.fill(15);d[0]=1;d[1]=2;calls++;
        if(four(d,(1u<<26)-1,c)){
            assert(check(c));int allow[26],sig=0;
            for(int v=9;v<26;v++){
                int a=c[cn[v][0]],b=c[cn[v][1]],s=c[v];
                allow[v]=a==b?15^(1<<s)^(1<<a):(1<<a)|(1<<b);
                assert(pc(allow[v])==2);
            }
            for(int v:markv)sig=12*sig+dig[c[v]][lb(15^allow[v]^(1<<c[v]))];
            U mask=masks[sig]&orderMask;assert(mask&(1u<<p));
            for(int i=0;i<12;i++){
                int u=fr[i];U b=0;
                for(U q=legal[i];q;q&=q-1){
                    int j=lb(q),v=fr[j];
                    if((allow[v]&(1<<c[u]))&&(allow[u]&(1<<c[v])))b|=1u<<j;
                }okmate[i]=b;
            }
            cut(4095,0,mask);assert(!(todo[id]&(1u<<p)));
        }else{
            fails++;c.fill(-1);memset(nodes,0,sizeof nodes);
            if(fresh(c,0,0,26)){
                assert(check(c));C no;no.fill(-1);memset(nodes,0,sizeof nodes);assert(!fresh(no,0,0,4));
                printf("CANDIDATE %d %d %d\nEDGES",si,p,id);
                for(int v=0;v<26;v++)for(int u:N[v])if(v<u)printf(" %d,%d",v,u);
                printf("\nCOLOURS");for(int a:c)printf(" %d",a);
                printf("\nNODES4");for(L a:nodes)printf(" %lld",a);puts("");fflush(stdout);exit(42);
            }
            for(L a:nodes)unc+=a;todo[id]&=~(1u<<p);
        }
    }
}
int main(int argc,char**argv){
    for(auto &p:perm)for(int &v:p)assert(scanf("%d",&v)==1);tables();
    for(int si=0;scanf("%u",&orderMask)==1;si++){
        for(int &v:markv)assert(scanf("%d",&v)==1);
        for(int &v:fr)assert(scanf("%d",&v)==1);
        for(int i=9;i<26;i++)for(int &u:cn[i])assert(scanf("%d",&u)==1);
        if(si<atoi(argv[1])||si>=atoi(argv[2]))continue;
        work(si);printf("R %d %d %lld %lld %lld %lld\n",si,pc(orderMask),nmatch,calls,fails,unc);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    w=Path(td)
    (w/"f.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(w/"f.cpp"),"-o",str(w/"f")],check=True)
    data="\n".join(" ".join(map(str,row)) for row in [*ps,*geom])+"\n"
    try:
        proc=subprocess.run([str(w/"f"),"0","1990"],input=data.encode(),capture_output=True,timeout=246)
        out=proc.stdout; print("exit",proc.returncode,proc.stderr.decode()[-1500:])
    except subprocess.TimeoutExpired as ex:
        out=ex.stdout or b""; print("time slice exhausted")
    totals=Counter(); types={}; last=-1
    for line in out.decode().splitlines():
        if not line.startswith("R "): print(line); continue
        si,o,m,c,f,n=map(int,line.split()[1:]);last=si
        z=Counter(shapes=1,orders=o,pairs=o*m,solver_calls=c,four_failures=f,unrestricted_nodes=n)
        totals+=z;types.setdefault(tuple(map(len,ss[si])),Counter()).update(z)
    print("last completed shape",last,"totals",dict(totals))
    for key,v in types.items(): print(key,dict(v))
```
