```python
from itertools import combinations
from collections import Counter
import networkx as nx
import pathlib, subprocess, tempfile, shutil, time, math

# Rebuild the two nonempty strata from turn 1; print every quotient in full
# so subsequent computations do not depend on persistence of temporary files.
enum_src = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
using H=__uint128_t;
int pc(unsigned x){return __builtin_popcount(x);}
int lb(unsigned x){return __builtin_ctz(x);}
int T,et,D[5],a[10],b[10],col[5],cap[5],touch[32],w[32],ok[32],suf[33];
int types[32],cost[32],k,cover[33],mw[33],sa;
vector<array<int,32>> aut;
H u[32],A[120];
bool independent(unsigned p,int n,const unsigned *g){
    if(n==1)return p;
    while(pc(p)>=n){
        int i=lb(p);p&=p-1;
        if(independent(p&~g[i],n-1,g))return true;
    }
    return false;
}
void finish(int sb){
    H B=0;for(int x:b)B+=u[x];
    for(int j=0;j<(int)aut.size();j++){
        if(A[j]!=A[0] && sa!=sb)continue;
        H h=0;for(int x:b)h+=u[aut[j][x]];
        if((A[j]==A[0] && h>B) ||
           (sa==sb && (h>A[0] || (h==A[0] && A[j]>B))))return;
    }
    unsigned g[25]={};
    auto link=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int i=0;i<10;i++){
        for(int j=0;j<10;j++)if(!(a[i]&b[j]))link(i,10+j);
        for(int t=0;t<5;t++){
            if(a[i]>>t&1)link(i,20+t);
            if(b[i]>>t&1)link(10+i,20+t);
        }
    }
    for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(D[i]>>j&1)link(20+i,20+j);
    int deg=0;
    for(int i=0;i<25;i++){
        deg+=pc(g[i]);if(pc(g[i])>10)return;
        for(int j=0;j<i;j++)
            if(bool(g[i]>>j&1)==bool(g[i]&g[j]))return;
    }
    if(deg<240 || independent((1u<<25)-1,11,g))return;
    for(auto x:g)cout<<x<<" ";cout<<"\n";
}
void genb(int low,int n,int s,int budget,int used){
    if(s>=sa && used==31)finish(s);
    if(n==9 || (used|cover[low])!=31 || s+(9-n)*mw[low]<sa)return;
    for(int i=low;i<k;i++){
        int y=types[i];if(cost[i]>budget)continue;
        bool good=true;
        for(int z=y;z;z&=z-1)if(!cap[lb(z)])good=false;
        if(!good)continue;
        for(int z=y;z;z&=z-1)--cap[lb(z)];
        b[n]=y;genb(i,n+1,s+w[y],budget-cost[i],used|y);b[n]=0;
        for(int z=y;z;z&=z-1)++cap[lb(z)];
    }
}
void side(int sum){
    int budget=sum+et-20;
    for(int t=0;t<5;t++){
        cap[t]=10-pc(D[t])-pc(col[t]);if(!col[t]||cap[t]<1)return;
    }
    for(int y=1;y<32;y++){
        touch[y]=touch[y&(y-1)]|col[lb(y)];
        if(ok[y] && pc(touch[y])<w[y])return;
    }
    k=0;int cheap[5]={99,99,99,99,99};
    for(int y=1;y<32;y++)if(ok[y]){
        int c=pc(touch[y])-w[y];if(c>budget)continue;
        bool good=true;
        for(int t=0;t<5;t++)
            if(!(y>>t&1) && !(D[t]&y) && !(col[t]&~touch[y]))good=false;
        if(!good)continue;
        types[k]=y;cost[k++]=c;
        for(int z=y;z;z&=z-1)cheap[lb(z)]=min(cheap[lb(z)],c);
    }
    int ub=0;for(int t=0;t<5;t++){
        if(cheap[t]>budget)return;
        ub+=min(cap[t],cheap[t]?budget/cheap[t]:9);
    }
    if(ub<sum)return;
    mw[k]=cover[k]=0;
    for(int i=k-1;i>=0;i--){
        cover[i]=cover[i+1]|types[i];mw[i]=max(mw[i+1],w[types[i]]);
    }
    int dp[6]={};
    for(int n=0;n<9;n++){
        int old[6];copy_n(dp,6,old);
        for(int c=0;c<=budget;c++)for(int i=0;i<k;i++)
            if(cost[i]<=c)dp[c]=max(dp[c],old[c-cost[i]]+w[types[i]]);
    }
    if(dp[budget]<sum)return;
    sa=sum;genb(0,0,0,budget,0);
}
void gena(int i,int low,int sum){
    if(sum>25-et || sum+(10-i)*suf[low]<20-et)return;
    if(i==10){side(sum);return;}
    for(int x=low;x<32;x++)if(ok[x]){
        int ns=sum+w[x];if(ns>25-et || ns+(9-i)*suf[x]<20-et)continue;
        H target=A[0]+u[x];bool good=true;
        for(int j=1;j<(int)aut.size();j++)if(A[j]+u[aut[j][x]]>target){good=false;break;}
        if(!good)continue;
        a[i]=x;
        for(int j=0;j<(int)aut.size();j++)A[j]+=u[aut[j][x]];
        for(int z=x;z;z&=z-1)col[lb(z)]|=1<<i;
        gena(i+1,x,ns);
        for(int z=x;z;z&=z-1)col[lb(z)]^=1<<i;
        for(int j=0;j<(int)aut.size();j++)A[j]-=u[aut[j][x]];
    }
}
int main(int argc,char**argv){
    T=stoi(argv[1]);int h=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,h++)if(T>>h&1){
        D[i]|=1<<j;D[j]|=1<<i;et++;
    }
    array<int,5>p={0,1,2,3,4};
    do{
        array<int,32>f={};
        for(int x=1;x<32;x++)f[x]=f[x&(x-1)]|1<<p[lb(x)];
        bool good=true;for(int t=0;t<5;t++)if(f[D[t]]!=D[p[t]])good=false;
        if(good)aut.push_back(f);
    }while(next_permutation(p.begin(),p.end()));
    for(int x=31;x>=0;x--){
        u[x]=H(1)<<(4*(31-x));w[x]=pc(x);ok[x]=1;
        for(int z=x;z;z&=z-1)if(D[lb(z)]&x)ok[x]=0;
        suf[x]=max(suf[x+1],ok[x]?w[x]:0);
    }
    for(int j=0;j<(int)aut.size();j++)A[j]=u[0];
    gena(1,0,0);
}
'''
order_src = r'''
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
int k,remn[25],blue[25],seed[10],sol[25];
long long nodes,base,limit;
bool stopped;
bool good(const int *s,int n){
    int L[25],R[25];fill_n(L,n,1);fill_n(R,n,1);
    for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
        if(blue[s[i]]>>s[j]&1)continue;
        int a=1+L[j],b=1+R[i];
        if(a>10||b>10)return false;
        R[i]=max(R[i],a);L[j]=max(L[j],b);
    }
    return true;
}
void ins(const int*s,int n,int p,int t,int *z){
    copy_n(s,p,z);z[p]=t;copy(s+p,s+n,z+p+1);
}
bool dfs(const int*s,int n){
    if(n==25){copy_n(s,n,sol);return true;}
    if(++nodes>limit){stopped=true;return false;}
    int best=-1,nopts=99,tmp[25];unsigned opts=0;
    for(int t=0;t<k;t++)if(remn[t]){
        int first=n;
        while(first && s[first-1]!=t)--first;
        unsigned ok=0;int cnt=0;
        for(int p=first;p<=n;p++){
            ins(s,n,p,t,tmp);
            if(good(tmp,n+1)){ok|=1u<<p;cnt++;}
            if(cnt>nopts)break;
        }
        if(!cnt)return false;
        if(cnt<nopts || (cnt==nopts && remn[t]>remn[best])){
            best=t;nopts=cnt;opts=ok;
        }
    }
    --remn[best];
    while(opts && !stopped){
        int p=__builtin_ctz(opts);opts&=opts-1;ins(s,n,p,best,tmp);
        if(dfs(tmp,n+1))return true;
    }
    ++remn[best];return false;
}
int main(int argc,char**argv){
    limit=atoll(argv[1]);cin>>k;
    for(int i=0;i<k;i++)cin>>remn[i];
    for(int i=0;i<k;i++)cin>>blue[i];
    int nc;cin>>nc;int j=0;
    while(nc--){int t;cin>>t;while(remn[t]){seed[j++]=t;--remn[t];}}
    assert(j==10);sort(seed,seed+10);
    do{
        if(lexicographical_compare(seed,seed+10,make_reverse_iterator(seed+10),make_reverse_iterator(seed)))continue;
        ++base;
        if(dfs(seed,10)){
            cout<<"SAT";for(int t:sol)cout<<" "<<t;cout<<endl;return 0;
        }
        if(stopped)break;
    }while(next_permutation(seed,seed+10));
    cout<<(stopped?"UNKNOWN":"UNSAT")<<" seed orders entered "<<base<<" DFS nodes "<<nodes<<endl;
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix="mask25_") as folder:
    p=pathlib.Path(folder)
    for name,src in (("graphs",enum_src),("orders",order_src)):
        f=p/(name+".cpp");f.write_text(src)
        subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(f),"-o",str(p/name)],check=True)
    graphs=[]
    for tm,expected in [(840,15),(0,34)]:
        rows=subprocess.check_output([str(p/"graphs"),str(tm)],text=True).splitlines()
        assert len(rows)==expected,(tm,len(rows))
        for row in rows:
            g=list(map(int,row.split()))
            types=list(dict.fromkeys(g))
            q=nx.Graph()
            for i,x in enumerate(types):q.add_node(i,w=g.count(x))
            q.add_edges_from((i,j) for i,j in combinations(q,2) if types[i]>>g.index(types[j])&1)
            for old,marks in graphs:
                if nx.is_isomorphic(q,old,node_match=lambda a,b:a["w"]==b["w"]):
                    marks.append(tm);break
            else:
                graphs.append((q,[tm]))
    jobs=[]
    print("unmarked isomorphism types",len(graphs),flush=True)
    for i,(q,marks) in enumerate(graphs):
        w=[q.nodes[t]["w"] for t in q]
        c=min((sorted(c) for c in nx.find_cliques(nx.complement(q)) if sum(w[t] for t in c)==10),
              key=lambda c:(math.factorial(10)//math.prod(math.factorial(w[t]) for t in c),c))
        adj=[sum(1<<j for j in q[t]) for t in q]
        data=[len(w),*w,*adj,len(c),*c]
        jobs.append(" ".join(map(str,data)))
        print("id",i,"marks",dict(Counter(marks)),"input",jobs[-1],flush=True)
    for i,job in enumerate(jobs):
        left=275-(time.monotonic()-start)
        if left<1:break
        try:
            ans=subprocess.run([str(p/"orders"),"75000"],input=job,text=True,capture_output=True,
                               check=True,timeout=min(left,20)).stdout.strip()
        except subprocess.TimeoutExpired:
            ans="UNKNOWN (time)"
        print("order",i,ans,flush=True)
        if ans.startswith("SAT"):break
```
