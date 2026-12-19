```python
import subprocess, tempfile
from pathlib import Path
from itertools import combinations
from functools import lru_cache

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int idx(U b){return __builtin_ctzll(b);}
int pop(U b){return __builtin_popcountll(b);}
U afters[41][40][40];
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int status(int a,int b){
    if(a==3||b==3)return (a==3?b:a)%8<3?1:-1;
    if(a>=8 && b<8)swap(a,b);
    a%=8;b%=8;
    if(a<3 && b<3)return a>=b?-1:0;
    if((a<3 && b==5)||(a==4 && b<3)||(a==4 && b==5))return -1;
    return 0;
}
struct Graph{
    int n=0,lab[40]={};
    U r[40]={},b[40]={};
    void mark(int i,int j,int s){
        if(!s)return;
        U* row=s==1?b:r;
        row[i]|=bit(j);row[j]|=bit(i);
    }
    Graph insert(int p,int t)const{
        Graph g;g.n=n+1;g.lab[p]=t;U lo=bit(p)-1;
        for(int i=0;i<n;i++){
            int h=i+(i>=p);
            g.lab[h]=lab[i];
            g.r[h]=(r[i]&lo)|((r[i]&~lo)<<1);
            g.b[h]=(b[i]&lo)|((b[i]&~lo)<<1);
        }
        for(int i=0;i<g.n;i++)if(i!=p)
            g.mark(i,p,i<p?status(g.lab[i],t):status(t,g.lab[i]));
        return g;
    }
    // A red edge can be extended inwards AND outwards. If their
    // vertex counts sum to 10, this edge must be blue.
    bool redpass(bool force,bool &changed){
        unsigned char l[40][40],h[40][40];
        int col[40];fill(col,col+n,1);
        for(int i=n-2;i>=0;i--){
            int row=1;
            for(int j=i+1;j<n;j++){
                int a=col[j],v=row;
                l[i][j]=a;h[i][j]=v;
                if(r[i]&bit(j)){
                    if(max(a,v)>=9)return false;
                    row=max(row,1+a);col[j]=max(col[j],1+v);
                }
            }
        }
        if(!force)return true;
        fill(col,col+n,1);
        for(int i=0;i<n-1;i++){
            int row=1;
            for(int j=n-1;j>i;j--){
                int a=col[j],v=row;
                if(max(v+l[i][j],a+h[i][j])>=10 && !(b[i]&bit(j))){
                    if(r[i]&bit(j))return false;
                    mark(i,j,1);changed=true;
                }
                if(r[i]&bit(j)){
                    row=max(row,1+a);col[j]=max(col[j],1+v);
                }
            }
        }
        return true;
    }
    bool close(){
        U lev[3]={};int lv[3][9],ct[3]={};
        for(int i=0;i<n;i++)if(lab[i]%8<3){
            int a=lab[i]%8;lev[a]|=bit(i);lv[a][ct[a]++]=i;
        }
        for(;;){
            bool ch=false;
            if(!redpass(true,ch))return false;
            for(int i=0;i<n;i++){
                for(int a=0;a<3;a++)if(!(lev[a]&bit(i))){
                    U avail=lev[a]&~r[i];
                    if(!avail)return false;
                    if(!(avail&(avail-1)) && !(avail&b[i])){
                        mark(i,idx(avail),1);ch=true;
                    }
                }
            }
            // In any two full levels the blue bipartite graph must
            // have a perfect matching. Detect indispensable matched edges.
            for(int a=0;a<3;a++)for(int d=a+1;d<3;d++){
                int own[40];fill(own,own+n,-1);
                U seen;
                auto augment=[&](auto&& self,int u)->bool{
                    U xs=lev[d]&~r[lv[a][u]];
                    while(xs&~seen){
                        int j=idx(xs&~seen);seen|=bit(j);
                        if(own[j]<0||self(self,own[j])){own[j]=u;return true;}
                    }
                    return false;
                };
                for(int u=0;u<9;u++){seen=0;if(!augment(augment,u))return false;}
                int to[9],reach[9]={};
                for(int v=0;v<9;v++){
                    int j=lv[d][v],k=own[j];to[k]=j;
                    for(int u=0;u<9;u++)if(u!=k && !(r[lv[a][u]]&bit(j)))
                        reach[u]|=1<<k;
                }
                for(int k=0;k<9;k++)for(int u=0;u<9;u++)
                    if(reach[u]&(1<<k))reach[u]|=reach[k];
                for(int u=0;u<9;u++)if(!(reach[u]&(1<<u)) && !(b[lv[a][u]]&bit(to[u]))){
                    mark(lv[a][u],to[u],1);ch=true;
                }
            }
            // A four-edge clockwise blue path forces its closing edge red.
            for(int i=0;i<n;i++){
                U f=b[i];
                for(int len=2;len<=4 && f;len++){
                    U t=0;
                    while(f){int j=idx(f);f&=f-1;t|=b[j]&afters[n][i][j];}
                    f=t;
                }
                if(f&b[i])return false;
                f&=~r[i];
                if(f)ch=true;
                while(f){int j=idx(f);f&=f-1;mark(i,j,-1);}
            }
            if(!ch)return true;
        }
    }
};
Graph base(const string&w,int c){
    Graph g;string seq=w.substr(c)+"3"+w.substr(0,c);
    int z=w.size()-c;
    for(char t:seq){
        int j=g.n++;g.lab[j]=t-'0'+(j<z?8:0);
        for(int i=0;i<j;i++)g.mark(i,j,status(g.lab[i],g.lab[j]));
    }
    return g;
}
vector<array<int,4>> trie(1);
vector<pair<string,int>> cores;
void join(string&s,int a,int b,int d){
    if(s.size()==28){
        int c=s.find('3');string w=s.substr(0,c)+s.substr(c+1);
        bool ch=false;
        if(base(w,c).redpass(false,ch))cores.push_back({w,c});
        return;
    }
    int A[4]={trie[a][0],trie[a][1],a,trie[a][3]};
    int B[4]={trie[b][0],b,trie[b][1],trie[b][3]};
    int D[4]={d,trie[d][0],trie[d][1],trie[d][3]};
    for(int t=0;t<4;t++)if((t==2||A[t])&&(t==1||B[t])&&(t==0||D[t])){
        s.push_back('0'+t);join(s,A[t],B[t],D[t]);s.pop_back();
    }
}
struct Work{string w;int c;U mask;};
long long nodes=0,limit;double deadline;
Graph witness;
int color(Graph &g){
    if(++nodes>limit||now()>deadline)return -1;
    int x=-1,y=-1,best=100;
    for(int i=0;i<g.n;i++){
        U free=(bit(g.n)-1)&~(g.r[i]|g.b[i]|bit(i));
        if(free && pop(free)<best){best=pop(free);x=i;y=idx(free);}
    }
    if(x<0){witness=g;return 1;}
    for(int s:{1,-1}){
        Graph h=g;h.mark(x,y,s);
        if(h.close()){int v=color(h);if(v)return v;}
    }
    return 0;
}
int place(const Graph &g,int c,U mask,int p0,int k){
    if(++nodes>limit||now()>deadline)return -1;
    if(k==12){Graph h=g;return color(h);}
    U choices=mask&~(bit(2*p0)-1);
    while(choices){
        int t=idx(choices),p=t/2;choices&=choices-1;
        Graph h=g.insert(p+k,4+t%2+(p<=27-c?8:0));
        if(h.close()){
            int v=place(h,c,mask,p,k+1);if(v)return v;
        }
    }
    return 0;
}
int main(){
    double start=now();deadline=start+254;
    for(int n=2;n<=40;n++)for(int i=0;i<n;i++)
        for(int j=(i+1)%n;j!=i;j=(j+1)%n)
            for(int k=(j+1)%n;k!=i;k=(k+1)%n)afters[n][i][j]|=bit(k);
    string w=string(9,'0')+string(9,'1');int np=0;
    do{
        int d=0;bool dy=true,ch=false;
        for(char a:w){d+=a=='0'?1:-1;if(d<0)dy=false;}
        if(!dy)continue;
        for(int c=0;c<=18;c++)if(base(w,c).redpass(false,ch)){
            np++;int u=0;
            for(char a:w.substr(0,c)+"3"+w.substr(c)){
                int t=a-'0';
                if(!trie[u][t]){trie[u][t]=trie.size();trie.push_back({});}
                u=trie[u][t];
            }
        }
    }while(next_permutation(w.begin(),w.end()));
    string s;join(s,0,0,0);
    set<pair<string,int>> all(cores.begin(),cores.end());
    if(np!=476||all.size()!=25236||all.size()!=cores.size())return 2;
    for(auto [v,c]:cores){
        reverse(v.begin(),v.end());for(char &a:v)a='2'-(a-'0');
        if(!all.count({v,27-c}))return 3;
    }
    int rootdead=0,onedead=0,done=0;vector<Work> todo;map<int,int> hist;
    for(const auto &[v,c]:cores)if(c<=13){
        if(now()>deadline-65)break;
        done+=2;Graph g=base(v,c);
        if(!g.close()){rootdead+=2;continue;}
        U mask=0;
        for(int p=0;p<=28;p++)for(int side=0;side<2;side++){
            int gap=(c+p)%28,hit=0;
            for(int j=0;j<27;j++)if((j<gap)==(side==0))hit|=1<<(v[j]-'0');
            if(hit!=7)continue;
            Graph h=g.insert(p,4+side+(p<=27-c?8:0));
            if(h.close())mask|=bit(2*p+side);
        }
        hist[pop(mask)]+=2;
        if(mask)todo.push_back({v,c,mask});else onedead+=2;
    }
    cout<<"screened "<<done<<" root_exhausted "<<rootdead<<" single_exhausted "<<onedead
        <<" untested "<<25236-done<<" type_histogram";
    for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;
    cout<<" seconds "<<now()-start<<endl;
    sort(todo.begin(),todo.end(),[](auto&a,auto&b){
        if(pop(a.mask)!=pop(b.mask))return pop(a.mask)<pop(b.mask);
        if(a.w!=b.w)return a.w<b.w;return a.c<b.c;
    });
    int exhausted=0,budget=0,attempt=0;
    for(const auto &q:todo){
        if(now()>deadline)break;
        Graph g=base(q.w,q.c);if(!g.close())return 4;
        nodes=0;limit=400;int v=place(g,q.c,q.mask,0,0);
        attempt+=2;
        if(v==0)exhausted+=2;else if(v<0)budget+=2;
        if(attempt<=8 || v==1)cout<<"joint_example "<<q.w<<" "<<q.c<<" types "<<pop(q.mask)
            <<" status "<<(v==0?"UNSAT":v==1?"SAT":"LIMIT")<<" nodes "<<nodes<<endl;
        if(v==1){
            cout<<"BLUE";for(int i=0;i<40;i++)cout<<" "<<witness.b[i];cout<<endl;break;
        }
    }
    cout<<"joint_exhausted "<<exhausted<<" joint_budget_stops "<<budget
        <<" joint_unattempted "<<2*todo.size()-attempt<<" seconds "<<now()-start<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'d27.cpp'
    p.write_text(src)
    exe=p.with_suffix('')
    subprocess.run(['g++','-std=c++17','-O3',str(p),'-o',str(exe)],check=True)
    proc=subprocess.run([str(exe)],text=True,stdout=subprocess.PIPE,check=True)
    print(proc.stdout, end='')
    for line in proc.stdout.splitlines():
        if not line.startswith("BLUE "):
            continue
        masks=list(map(int,line.split()[1:]))
        def blue(i,j):
            return masks[i]>>j&1
        assert len(masks)==40 and all(blue(i,j)==blue(j,i) for i in range(40) for j in range(40))
        @lru_cache(None)
        def red(i,j,t,direction):
            if blue(i,j): return 0
            if t==2: return 1
            if direction==0: return sum(red(k,j,t-1,1) for k in range(i+1,j))
            return sum(red(i,k,t-1,0) for k in range(i+1,j))
        I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
        C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a)
              for a,b,c,d,e in combinations(range(40),5))
        print("independent (I,R,C)",(I,R,C))
        assert (I,R,C)==(0,0,0)
```
