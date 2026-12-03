```python
from pathlib import Path
import subprocess, time
work = Path("/tmp/p6-order23-oug29miy")
assert (work/"base12.g6").is_file()
(work/"game.hpp").write_text(r'''
#pragma once
#include "graph.hpp"
inline bool folded(const G&g){
    for(int i=0;i<g.n;++i)for(int j=0;j<g.n;++j)
        if(i!=j && !(g.a[i]&~(g.a[j]|bit(j))))return true;
    return false;
}
inline bool hard(const G&g,M t){
    while(t){
        M c=g.component(t);t^=c;
        if(!g.copwin(c))return true;
    }
    return false;
}
// Robber stays on F; all cops use the whole current graph.
inline bool resist1(const G&g,M F){
    M s[24],d[24],t[24];
    for(int i=0;i<g.n;++i){
        s[i]=F&~(g.a[i]|bit(i));
        if(!s[i])return false;
    }
    for(;;){
        for(int i=0;i<g.n;++i){
            M v=s[i],m=v;
            while(v)m|=g.a[id(pop(v))];
            d[i]=m;
        }
        bool ch=false;
        for(int i=0;i<g.n;++i){
            M v=g.a[i]|bit(i),m=s[i];
            while(v && m)m&=d[id(pop(v))];
            if(!m)return false;
            t[i]=m;ch|=m!=s[i];
        }
        if(!ch)return true;
        copy_n(t,g.n,s);
    }
}
inline bool resist2(const G&g,M F){
    M s[24][24],r[24][24],a[24][24],N[24];
    for(int i=0;i<g.n;++i)N[i]=g.a[i]|bit(i);
    for(int i=0;i<g.n;++i)for(int j=0;j<g.n;++j){
        s[i][j]=F&~(N[i]|N[j]);
        if(!s[i][j])return false;
    }
    for(;;){
        for(int i=0;i<g.n;++i)for(int j=0;j<=i;++j){
            M v=s[i][j],m=v;
            while(v)m|=g.a[id(pop(v))];
            r[i][j]=r[j][i]=m;
        }
        for(int i=0;i<g.n;++i)for(int j=0;j<g.n;++j){
            M v=N[j],m=F;
            while(v && m)m&=r[i][id(pop(v))];
            a[i][j]=m;
        }
        bool ch=false;
        for(int i=0;i<g.n;++i)for(int j=0;j<=i;++j){
            M v=N[i],m=s[i][j];
            while(v && m)m&=a[id(pop(v))][j];
            if(!m)return false;
            ch|=m!=s[i][j];s[i][j]=s[j][i]=m;
        }
        if(!ch)return true;
    }
}
''')
(work/"cores.cpp").write_text(r'''
#include "game.hpp"
#include <cstdio>
struct Search{
    int h,D,m,L;
    G g;
    M F;
    vector<M> X;
    vector<int8_t> pairs;
    int chosen[12]{};
    unsigned long long stages[12]{}, seeds=0,usable=0,finished=0;
    unordered_set<string> found;
    ofstream &out;
    Search(int h_,int d_,ofstream &o):h(h_),D(d_),m(h-D-1),F(bit(m)-1),out(o){}
    int options(int p,int q){
        int8_t &ans=pairs[p*L+q];
        if(ans>=0)return ans;
        G t=g;
        while(t.n>m+1)t.delLast();
        M P=X[p],Q=X[q];
        t.add(bit(m)|P);
        for(M k=Q;k;)
            if(pc(t.a[id(pop(k))])>=D)return ans=0;
        ans=0;
        for(int e=0;e<=1;++e){
            if(1+e+max(pc(P),pc(Q))>D)continue;
            t.add(bit(m)|Q|(M(e)<<(m+1)));
            if(!t.p6at(t.n-1) && resist1(t,F))ans|=1<<e;
            t.delLast();
        }
        return ans;
    }
    void dfs(int s,int lo){
        ++stages[s];
        if(s==D){
            if(folded(g))return;
            if(g.component(g.full())!=g.full())return;
            for(int i=0;i<h;++i)
                if(!hard(g,g.full()&~(g.a[i]|bit(i))))return;
            ++finished;
            if(!resist2(g,g.full()))return;
            string k=g.key();
            if(found.insert(k).second)out<<k<<'\n';
            return;
        }
        M sat=0;
        for(int i=0;i<g.n;++i)if(pc(g.a[i])==D)sat|=bit(i);
        for(int j=lo;j<L;++j){
            M Y=X[j];
            if(Y&sat)continue;
            M forced=0,maybe=0;
            bool ok=true;
            for(int i=0;i<s;++i){
                int v=m+1+i,op=options(chosen[i],j);
                if(!op || (op==2 && (sat&bit(v)))){ok=false;break;}
                if(op==2)forced|=bit(v);
                if(op==3 && !(sat&bit(v)))maybe|=bit(v);
            }
            if(!ok||1+pc(Y)+pc(forced)>D)continue;
            // A fold between two base vertices cannot be repaired on the last extension.
            if(s==D-1){
                bool fail=false;
                for(int i=0;i<m&&!fail;++i)for(int v=0;v<m;++v){
                    if(i!=v && !(g.a[i]&~(g.a[v]|bit(v))) &&
                        (!(Y&bit(i)) || (Y&bit(v)))){fail=true;break;}
                }
                if(fail)continue;
            }
            chosen[s]=j;
            for(M t=maybe;;t=(t-1)&maybe){
                M z=Y|bit(m)|forced|t;
                if(pc(z)<=D){
                    g.add(z);
                    if(s<2 || (!g.p6at(g.n-1) && resist1(g,F)))dfs(s+1,j);
                    g.delLast();
                }
                if(!t)break;
            }
        }
    }
    void seed(const string &row){
        g=G::decode(row);
        if(g.delta()>D)return;
        for(int i=0;i<m;++i)if(!g.a[i])return; // b would fold onto w
        ++seeds;
        M allow=0;
        for(int i=0;i<m;++i)if(pc(g.a[i])<D)allow|=bit(i);
        g.add(0);
        X.clear();
        for(M x=allow;x;x=(x-1)&allow){
            if(pc(x)>=D)continue;
            g.add(bit(m)|x);
            if(!g.p6at(g.n-1) && resist1(g,F))X.push_back(x);
            g.delLast();
        }
        if(X.empty())return;
        ++usable;
        L=X.size();pairs.assign(L*L,-1);
        dfs(0,0);
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    int h=stoi(argv[1]),d=stoi(argv[2]),m=h-d-1;
    string name="free"+to_string(h)+"d"+to_string(d)+".g6";
    if(ifstream(name).good()){cout<<name<<" complete\n";return 0;}
    ifstream f("hard"+to_string(m)+".g6");
    if(!f)return 2;
    ofstream out(name+".part");
    Search S(h,d,out);
    string row;
    while(f>>row)S.seed(row);
    out.close();
    if(rename((name+".part").c_str(),name.c_str()))return 3;
    cout<<"h="<<h<<" D="<<d<<" hard seeds without isolates="<<S.seeds
        <<" nonempty single list="<<S.usable<<" completions before exact game="<<S.finished
        <<" fold-free cores="<<S.found.size()<<" stages";
    for(int i=0;i<=d;++i)cout<<" "<<S.stages[i];
    cout<<endl;
}
''')
subprocess.run(["g++","-std=c++17","-O3","-o","cores","cores.cpp"],cwd=work,check=True)
deadline=time.monotonic()+253
for h,d in [(10,3),(10,4),(10,5),(11,3),(11,4),(11,5),(11,6),
            (14,6),(15,7),(14,7),(14,8)]:
    try:
        subprocess.run(["./cores",str(h),str(d)],cwd=work,check=True,
                       timeout=max(1,deadline-time.monotonic()))
    except subprocess.TimeoutExpired:
        print("Incomplete, not counted:",h,d,flush=True)
        break
```
