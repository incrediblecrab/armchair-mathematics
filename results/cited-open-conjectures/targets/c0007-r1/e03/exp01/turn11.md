```python
from itertools import combinations as C
from collections import Counter
from pathlib import Path
import tempfile, subprocess, shutil
import networkx as nx

# Remove the two-chain restriction: test ALL interior orders, modulo
# swapping blue-graph twins. Isomorphic deletion interiors need only
# one search because neither the new order nor the endpoints is fixed.
seed=int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
P=tuple(C(range(25),2))
G=nx.Graph()
G.add_nodes_from(range(25))
G.add_edges_from(p for i,p in enumerate(P) if not(seed>>i)&1)
bad=next(set(s) for s in C(range(25),6) if all(G.has_edge(i,j) for i,j in C(s,2)))
buckets={}
for u,v in P:
    if not bad.intersection((u,v)): continue
    H=G.subgraph(set(G)-{u,v}).copy()
    key=tuple(sorted(d for _,d in H.degree()))
    group=buckets.setdefault(key,[])
    for F,deletions in group:
        if nx.is_isomorphic(F,H):
            deletions.append((u,v))
            break
    else:
        group.append((H,[(u,v)]))
reps=[(H,ds) for group in buckets.values() for H,ds in group]
reps.sort(key=lambda t:(min(dict(t[0].degree()).values()),-t[0].number_of_edges(),-len(t[1])))
print("129 deletion pairs give",len(reps),"unordered interiors; multiplicities",
      dict(Counter(len(ds) for H,ds in reps)),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
const int U=(1<<23)-1;
int B[23],red[23],tw[23],ordr[23],pos[23],pre[24],col[23];
int deg4,deg45,edges,choice=-3,finalT,finalL;
vector<unsigned char> om(1<<23);
long long nodes,pr[8];
bool found,timeoutflag;
clk::time_point deadline;
int ix(int x){return __builtin_ctz((unsigned)x);}
int hi(int x){return 31-__builtin_clz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
int rightChoice(int T,int L){
    if(om[T]<4 && !(T&deg4) && !(L&T&deg45))return -1;
    for(int u=T;u;u&=u-1){
        int a=ix(u),r=(T^(1<<a))|pre[pos[a]];
        if(!(r&deg4) && !(r&L&deg45) && om[r]<4 && om[r&L]<3)return a;
    }
    return -2;
}
void dfs(int n,int rem,int S,int Tpos,int T,int L){
    if(found || timeoutflag)return;
    if((++nodes&8191)==0 && clk::now()>deadline){timeoutflag=true;return;}
    int LF=L,TF=T;
    // Append each still-unordered vertex to the current prefix in
    // isolation. A bad subsequence cannot be fixed by interleaving.
    // Every AP4 this predicts is certain to exist before vertex 25.
    // For left-red predictions use only ALREADY completed AP4s.
    for(int q=rem;q;q&=q-1){
        int v=ix(q),b=col[v];
        if((b&(b-1))&Tpos){pr[0]++;return;}
        if(b&Tpos)LF|=1<<v;
        int hit=b&S;
        if(hit)TF|=B[v]&pre[hi(hit)];
    }
    if(om[LF]>=4 || (LF&deg4)){pr[1]++;return;}
    // Required interior blue degrees are >=6 in the full graph.
    // Compare the unavoidable endpoint-edge cost with 90-e(interior).
    int mandatoryLeft=(pre[n]&~L)|deg4;
    int mandatoryRight=(LF&deg45)|deg4;
    int cost=100;
    for(int cross=0;cross<=1;cross++){
        int cl=max(pc(mandatoryLeft),6-cross);
        int cr=max(pc(mandatoryRight),6-cross);
        cost=min(cost,cross+max(cl+cr,pc(mandatoryLeft|mandatoryRight|deg45)
                                         +pc(mandatoryLeft&mandatoryRight)));
    }
    if(edges+cost>90){pr[2]++;return;}
    if(rightChoice(TF,LF)==-2){pr[3]++;return;}
    if(!rem){
        choice=rightChoice(T,L);
        if(choice==-2){pr[4]++;return;}
        finalT=T;finalL=L;found=true;return;
    }

    // Orders of future columns can already be constrained: if e alone
    // creates AP4 starts at prefix rows b, a later f with blue x,b
    // would complete AP6. Thus f MUST precede e. Cycles are impossible.
    int before[23]={};
    for(int q=rem;q;q&=q-1){
        int e=ix(q),hit=col[e]&S;
        if(!hit)continue;
        int pending=col[e]&((1<<hi(hit))-1);
        for(int w=rem^(1<<e);w;w&=w-1){
            int f=ix(w),b=col[f];
            if(pending&(b&(b-1)))before[e]|=1<<f;
        }
    }
    int unsettled=rem,can=0;
    while(unsettled){
        int roots=0;
        for(int q=unsettled;q;q&=q-1){
            int v=ix(q);
            if(!(before[v]&unsettled))roots|=1<<v;
        }
        if(!roots){pr[5]++;return;}
        if(unsettled==rem)can=roots;
        unsettled^=roots;
    }
    for(int q=can;q;q&=q-1){
        int v=ix(q),vb=1<<v,b=col[v],hit=b&S;
        if(tw[v]&rem)continue;
        int nt=T,ntp=Tpos;
        if(hit){int p=hi(hit);nt|=B[v]&pre[p];ntp|=b&((1<<p)-1);}
        int rest=rem^vb,upd=B[v]&rest;
        ordr[n]=v;pos[v]=n;pre[n+1]=pre[n]|vb;
        for(int w=upd;w;w&=w-1)col[ix(w)]|=1<<n;
        dfs(n+1,rest,S|b,ntp,nt,L|((Tpos&b)?vb:0));
        for(int w=upd;w;w&=w-1)col[ix(w)]^=1<<n;
        if(found||timeoutflag)return;
    }
}
int main(){
    int N;cin>>N;
    auto start=clk::now();
    for(int g=0;g<N;g++){
        int mult;cin>>mult;
        deg4=deg45=edges=0;bool excluded=false;
        for(int i=0;i<23;i++){
            cin>>B[i];int d=pc(B[i]);edges+=d;
            red[i]=U^B[i]^(1<<i);
            if(d<4)excluded=true;
            if(d==4)deg4|=1<<i;
            if(d<=5)deg45|=1<<i;
        }
        edges/=2;
        if(excluded || edges+11>90){
            cout<<"CASE "<<g<<" "<<mult<<" DEGREE 0"<<endl;continue;
        }
        for(int m=1;m<=U;m++){
            int b=ix(m),rem=m&(m-1);
            om[m]=max((int)om[rem],1+om[rem&red[b]]);
        }
        for(int i=0;i<23;i++){
            tw[i]=0;col[i]=0;
            for(int j=0;j<i;j++)
                if(!((B[i]^B[j])&~((1<<i)|(1<<j))))tw[i]|=1<<j;
        }
        double left=218-chrono::duration<double>(clk::now()-start).count();
        if(left<0.15){cout<<"UNSTARTED "<<N-g<<endl;break;}
        deadline=clk::now()+chrono::milliseconds((int)(1000*min(28.0,left/(N-g))));
        nodes=0;fill(pr,pr+8,0);found=timeoutflag=false;
        dfs(0,U,0,0,0,0);
        cout<<"CASE "<<g<<" "<<mult<<" "<<(found?"SAT":timeoutflag?"UNKNOWN":"EXHAUSTED")
            <<" "<<nodes<<" prunes";
        for(int i=0;i<6;i++)cout<<" "<<pr[i];
        cout<<endl;
        if(found){
            cout<<"MODEL "<<g<<" "<<choice<<" "<<finalT<<" "<<finalL;
            for(int p:ordr)cout<<" "<<p;
            cout<<endl;
            break;
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/"t.cc").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17",str(d/"t.cc"),"-o",str(d/"t")],check=True)
    data=[str(len(reps))]
    for H,ds in reps:
        verts=sorted(H)
        data.append(" ".join(map(str,[len(ds)]+[sum(1<<j for j,v in enumerate(verts)
                                                   if H.has_edge(u,v)) for u in verts])))
    p=subprocess.run([str(d/"t")],input="\n".join(data)+"\n",text=True,
                     capture_output=True,check=True)
    hist=Counter()
    for line in p.stdout.splitlines():
        w=line.split()
        if w[0]=="CASE":
            hist[w[3]]+=int(w[2])
            if int(w[1])<10 or w[3]=="SAT": print(line,flush=True)
        elif w[0]=="MODEL":
            gi,a,T,L,*order=map(int,w[1:])
            H,ds=reps[gi]
            vs=sorted(H)
            a=1 if a==-1 else order.index(a)+2
            blue={(i+2,j+2) for i,j in C(range(23),2) if H.has_edge(vs[order[i]],vs[order[j]])}
            blue.update((1,i+2) for i,v in enumerate(order) if not (L>>v)&1)
            blue.add((a,25))
            blue.update((i+2,25) for i,v in enumerate(order) if i+2>a and not(T>>v)&1)
            k5=sum(all(p not in blue for p in C(s,2)) for s in C(range(1,26),5))
            ap6=sum({(x,f),(b,f),(b,e),(c,e),(c,t)}<=blue
                    for x,b,c,t,e,f in C(range(1,26),6))
            mask=hex(sum(1<<i for i,p in enumerate(C(range(1,26),2)) if p not in blue))
            print("full certificate",a,k5,ap6,mask,flush=True)
            assert k5==ap6==0
        else: print(line,flush=True)
    print("deletion pairs by all-order result",dict(hist),
          "plus 171 omitted pairs that preserve the blue K6",flush=True)
```
