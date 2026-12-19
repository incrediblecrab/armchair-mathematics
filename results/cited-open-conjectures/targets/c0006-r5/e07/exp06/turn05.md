```python
import itertools as I
import subprocess, tempfile, shutil
from pathlib import Path
from collections import Counter
import networkx as nx

# All rooted reconstructions at (30,13) with one or two X twin classes.
# The other two saturated supports on <=2 X classes had no feasible weights.
G=(152,208,224,97,35,28,14,7)
H=nx.Graph()
H.add_nodes_from(range(8))
H.add_edges_from((i,j) for i in H for j in range(i) if G[i]>>j&1)
perms=[tuple(p[i] for i in H) for p in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
cliques=list(nx.find_cliques(nx.complement(H)))
weights=set()
for c in I.combinations(range(1,30),7):
    z=(0,)+c+(30,)
    w=tuple(b-a for a,b in zip(z,z[1:]))
    if any(w[i]+w[j]>12 for i in range(8) for j in range(i) if not (G[i]>>j&1)):continue
    if any(sum(w[i] for i in C)>12 for C in cliques):continue
    e=sum(w[i]*w[j] for i,j in H.edges)
    if e>=171:
        weights.add((e,min(tuple(w[i] for i in p) for p in perms)))
jobs=sorted(weights)
print("8-core profiles by exact red edges",sorted(Counter(e for e,w in jobs).items()),flush=True)
src=r'''
#include <algorithm>
#include <cstdio>
#include <ctime>
#include <cstring>
#include <cstdint>
using namespace std;
const int N=30,D=12,V=8,cm=1365,rm=682,all=2047;
int adj[V]={152,208,224,97,35,28,14,7},w[V],word[N],colcap[N],rowcap[N],T;
int K[60],nk,first,rrank[13][13],future[13];
long long nodes,cut[6]; bool timed;double deadline;
struct C {uint8_t q,good[13],need[13];};
struct S {uint16_t used[N]; C k[60];} st[N+1];
int pop(int x){return __builtin_popcount((unsigned)x);}
bool inevitable(int i,int rem,const S &s){
    for(int opts=rem;opts;opts&=opts-1){
        int t=__builtin_ctz(opts),r=0;
        for(int j=i;j<N;j++)if(!(adj[t]>>word[j]&1)){
            int a=all&~(r|s.used[j]);if(!a)return true;r|=(a&-a)&rm;
        }
    }
    return false;
}
bool dfs(int m,int rem,int waste){
    if(m==N)return true;
    if((++nodes&32767)==0 && double(clock())/CLOCKS_PER_SEC>=deadline){timed=true;return false;}
    int i=N-1-m; S &p=st[m],&s=st[m+1];
    for(int opts=m?rem:first;opts;opts&=opts-1){
        int t=__builtin_ctz(opts),bit=1<<t,rr=w[t]==1?(rem^bit):rem,r=0;
        word[i]=t;s.used[i]=0;bool ok=true;
        for(int j=i+1;j<N;j++){
            int u=p.used[j];s.used[j]=u;
            if(adj[t]>>word[j]&1)continue;
            int a=all&~(r|u);
            if(!a){ok=false;break;}
            int f=a&-a;r|=f&rm;s.used[j]=u|(f&cm);
        }
        if(!ok){cut[0]++;continue;}
        int wa=waste+rowcap[i]-pop(r);
        if(wa>T){cut[1]++;continue;}
        --w[t];int blue[V],extra=0;
        for(int a=0;a<V;a++){
            int d=i;
            for(int z=adj[a];z;z&=z-1)d-=w[__builtin_ctz(z)];
            blue[a]=d;
        }
        for(int j=i;j<N;j++){
            extra+=max(0,colcap[j]-pop(s.used[j])-blue[word[j]]);
            if(wa+extra>T){ok=false;break;}
        }
        if(!ok){++w[t];cut[2]++;continue;}
        for(int k=0;k<nk && ok;k++){
            C &z=s.k[k];z=p.k[k];int q=z.q;
            if(K[k]&bit){
                --z.q;
                for(int h=max(0,D-q);h<=min(D,D+2-q);h++)if(rrank[q][h]){
                    z.good[h]|=adj[t];
                    if(!(future[q-1]>>h&1) && (z.need[h]&~z.good[h])){ok=false;break;}
                }
            }else if(!(z.good[q]&bit)){
                if(!(future[q]>>q&1)||!(rr&adj[t]&K[k]))ok=false;
                else z.need[q]|=bit;
            }
        }
        if(!ok)cut[3]++;
        else if(m>=8 && inevitable(i,rr,s))cut[4]++;
        else if(dfs(m+1,rr,wa))return true;
        ++w[t];if(timed)return false;
    }
    return false;
}
int main(){
    for(int j=0;j<N;j++){
        colcap[j]=pop(cm&((1u<<j)-1));
        rowcap[j]=pop(rm&((1u<<(N-1-j))-1));
    }
    for(int q=1;q<=D;q++){
        future[q]=future[q-1];
        for(int h=0;h<=D;h++){
            int a=h+1+q+(q>h);
            if(a==D+2||a==D+3){rrank[q][h]=1;future[q]|=1<<h;}
        }
    }
    int id,ms;
    while(scanf("%d%d%d%d",&id,&T,&first,&ms)==4){
        for(int &x:w)if(scanf("%d",&x)!=1)return 2;
        if(scanf("%d",&nk)!=1||nk>60)return 2;
        memset(st,0,sizeof st);
        for(int k=0;k<nk;k++){
            if(scanf("%d",&K[k])!=1)return 2;
            st[0].k[k].q=D;
        }
        nodes=0;timed=false;deadline=double(clock())/CLOCKS_PER_SEC+ms*.001;
        bool hit=dfs(0,255,0);
        printf("%d %s %lld",id,hit?"FOUND":timed?"PARTIAL":"EXCLUDED",nodes);
        if(hit){printf(" ");for(int a:word)printf("%d",a);}
        puts("");fflush(stdout);
    }
}
'''
def verify(s):
    red=lambda i,j:G[s[i]]>>s[j]&1
    ed=[(i,j) for j in range(30) for i in range(j) if not red(i,j)]
    L=R={e:1 for e in ed}
    cnt=[]
    for h in range(3,14):
        L,R=({(i,j):sum(R.get((k,j),0) for k in range(i+1,j)) for i,j in ed},
             {(i,j):sum(L.get((i,k),0) for k in range(i+1,j)) for i,j in ed})
        cnt.append(sum(L.values()))
    return (435-len(ed),sum(red(i,j)*red(j,k)*red(i,k) for i,j,k in I.combinations(range(30),3)),*cnt[-2:])
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp);(p/"s.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-mpopcnt","-std=c++17",str(p/"s.cc"),"-o",str(p/"s")],check=True)
    lines=[]
    for a,(e,w) in enumerate(jobs):
        stabilizer=[p for p in perms if tuple(w[i] for i in p)==w]
        first=sum(1<<j for j in range(8) if j==min(p[j] for p in stabilizer))
        K=[sum(1<<i for i in c) for c in cliques if sum(w[i] for i in c)==12]
        lines.append((a,e-171,first,w,K))
    def run(ids,ms):
        inp="".join(" ".join(map(str,(a,t,f,ms,*w,len(K),*K)))+"\n" for a,t,f,w,K in (lines[i] for i in ids))
        proc=subprocess.run([str(p/"s")],input=inp,capture_output=True,text=True,check=True)
        for line in proc.stdout.splitlines():
            a,stat,nn,*word=line.split();a=int(a)
            if word:print("WITNESS",G,word[0],"certificate",verify(tuple(map(int,word[0]))),flush=True)
            yield a,stat,int(nn)
    outcomes={a:(s,n) for a,s,n in run(range(len(jobs)),1350)}
    todo=[a for a,(s,n) in outcomes.items() if s=="PARTIAL"]
    print("first sweep",sorted(Counter((jobs[a][0],s) for a,(s,n) in outcomes.items()).items()),flush=True)
    if todo:
        for a,s,n in run(todo,min(30000,142000//len(todo))):outcomes[a]=(s,n)
    for e in sorted(set(e for e,_ in jobs)):
        rows=[(a,s,n) for a,(s,n) in outcomes.items() if jobs[a][0]==e]
        print("edges",e,"outcomes",sorted(Counter(s for a,s,n in rows).items()),
              "complete DFS nodes",sum(n for a,s,n in rows if s=="EXCLUDED"),
              "unresolved profile IDs",[a for a,s,n in rows if s=="PARTIAL"])
```
