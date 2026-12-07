```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import shutil
import networkx as nx

# Finish the seven-extra atlas, starting with the first UNFINISHED base,
# not the base after it. H = extras belonging to a minimum connected
# ambient two-roamer-resistant territory Q. Marks in Q induce K_c + I.
# The same relaxation covers at most eight marks, not only exactly eight.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using M=uint32_t;
using U=__uint128_t;
M b(int i){return M(1)<<i;}
U B(int i){return U(1)<<i;}
int ix(M x){return __builtin_ctz(x);}
int lo(U x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
int pc(M x){return __builtin_popcount(x);}
int sizeU(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
auto start=chrono::steady_clock::now();
double seconds(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
long long clockcalls=0;
void budget(){if((++clockcalls&1023)==0 && seconds()>262)throw runtime_error("timeout");}
struct G{
    int n=0;array<M,20>a{};
    M all()const{return b(n)-1;}
    G add(M z)const{
        G g=*this;
        for(M t=z;t;t&=t-1)g.a[ix(t)]|=b(n);
        g.a[n]=z;++g.n;return g;
    }
    bool ext(int v,M allowed,int left)const{
        M t=a[v]&allowed;
        if(left==1)return t;
        allowed&=~a[v];
        for(;t;t&=t-1)if(ext(ix(t),allowed,left-1))return true;
        return false;
    }
    bool p6()const{
        for(int i=0;i<n;++i)if(ext(i,all()^b(i),5))return true;
        return false;
    }
    // With a P6-free parent the new vertex is at distance 0, 1, or 2
    // from a nearer endpoint of any new P6. Try only those three cases.
    bool new6()const{
        if(n<6)return false;
        int v=n-1; M old=b(v)-1;
        if(ext(v,old,5))return true;
        for(M t=a[v];t;t&=t-1){
            int u=ix(t);
            M allow=old&~(a[u]|b(u));
            if(ext(v,allow,4))return true;
            for(M j=a[u]&old&~a[v];j;j&=j-1){
                int w=ix(j);
                if(ext(v,allow&~(a[w]|b(w)),3))return true;
            }
        }
        return false;
    }
    bool cap()const{
        for(int i=0;i<n;++i)if(pc(a[i])>8)return false;
        return true;
    }
    M reach(M z)const{M s=z;for(;z;z&=z-1)s|=a[ix(z)];return s;}
    M comp(M t)const{
        M f=t&-t,s=f;
        while(f){f=reach(f)&t&~s;s|=f;}
        return s;
    }
    bool clique(M t)const{
        for(M z=t;z;z&=z-1)if(t&~(a[ix(z)]|(z&-z)))return false;
        return true;
    }
    bool one(M K)const{
        M T[20],S[20];
        for(int i=0;i<n;++i)if(!(T[i]=K&~(a[i]|b(i))))return true;
        for(;;){
            for(int i=0;i<n;++i)S[i]=reach(T[i]);
            bool ch=false;
            for(int i=0;i<n;++i){
                M z=T[i]&S[i];
                for(M q=a[i];q&&z;q&=q-1)z&=S[ix(q)];
                if(!z)return true;
                ch|=T[i]!=z;T[i]=z;
            }
            if(!ch)return false;
        }
    }
    bool anti(int v)const{
        M t=all()&~(a[v]|b(v));
        if(!t)return false;
        while(t){
            M K=comp(t);t^=K;
            if(pc(K)<4 || one(K))return false;
        }
        return true;
    }
    bool two(M K)const{
        M T[20][20],S[20][20],V[20][20];
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(!(T[i][j]=K&~(a[i]|a[j]|b(i)|b(j))))return true;
        for(;;){
            for(int i=0;i<n;++i)for(int j=0;j<n;++j)S[i][j]=reach(T[i][j]);
            for(int i=0;i<n;++i)for(int j=0;j<n;++j){
                M z=S[i][j];
                for(M t=a[i];t&&z;t&=t-1)z&=S[ix(t)][j];
                V[i][j]=z;
            }
            bool ch=false;
            for(int i=0;i<n;++i)for(int j=0;j<n;++j){
                M z=T[i][j]&V[i][j];
                for(M t=a[j];t&&z;t&=t-1)z&=V[i][ix(t)];
                if(!z)return true;
                ch|=T[i][j]!=z;T[i][j]=z;
            }
            if(!ch)return false;
        }
    }
};
G H;int id;
array<U,128> inc,own,other;
U single;
vector<array<unsigned char,128>> aut;
struct Count{
    long long ip=0,sets=0,structural=0,hard=0,rows=0,covered=0;
    void plus(const Count& c){
        ip+=c.ip;sets+=c.sets;structural+=c.structural;
        hard+=c.hard;rows+=c.rows;covered+=c.covered;
    }
    void out()const{cout<<ip<<" "<<sets<<" "<<structural<<" "<<hard<<" "<<rows<<" "<<covered;}
} cnt,total;
bool canonical(U I){
    for(auto &p:aut){
        U J=0;
        for(U t=I;t;t&=t-1)J|=B(p[lo(t)]);
        U diff=J^I;
        if(J&(diff&-diff))return false;
    }
    return true;
}
bool columns(U marks){
    U prefix[9],suffix=~U(0);int m[8],k=0;
    prefix[0]=~U(0);
    for(U t=marks;t;t&=t-1){
        m[k]=lo(t);prefix[k+1]=prefix[k]&other[m[k]];++k;
    }
    for(int i=k-1;i>=0;--i){
        if(!(prefix[i]&suffix&own[m[i]]))return false;
        suffix&=other[m[i]];
    }
    return true;
}
void eval(const G& g){
    if(g.n<10)return;
    ++cnt.sets;
    if(g.comp(g.all())!=g.all())return;
    for(int v=0;v<g.n;++v){
        M outside=g.all()&~(g.a[v]|b(v));
        if(pc(outside)<4)return;
        for(int u=0;u<g.n;++u)if(u!=v && !(g.a[u]&outside))return;
    }
    for(int v=0;v<g.n;++v)if(!g.anti(v))return;
    ++cnt.structural;
    if(g.two(g.all()))return;
    ++cnt.hard;
    M covered=0;
    for(int i=7;i<=g.n;++i){
        if(i==g.n && g.n==15)break;
        bool found=false;M owner=i<g.n?b(i):0;
        for(M z=0;z<128;++z){
            M A=owner|z;
            if(!A || g.clique(A) || pc(A)+(!owner)>8)continue;
            G p=g.add(A);
            if(p.new6())continue;
            p=p.add(b(g.n));
            if(p.new6()||p.two(g.all()))continue;
            found=true;covered|=A;
        }
        if(owner&&!found)return;
    }
    ++cnt.rows;
    if(covered!=g.all())return;
    ++cnt.covered;
    cout<<"UNRESOLVED Q atlas "<<id<<" masks";
    for(int i=0;i<g.n;++i)cout<<" "<<g.a[i];
    cout<<endl;
}
void cs(const G& g,int base,int k,U used,U poss,const array<U,128>& table){
    budget();
    if(k>=2)eval(g);
    if(g.n==15 || g.n+sizeU(poss)<10)return;
    M C=g.all()&~(b(base)-1);
    while(poss){
        int m=lo(poss);poss&=poss-1;
        U next=used|B(m);
        if(!columns(next))continue;
        G p=g.add(M(m)|C);
        if(p.cap())cs(p,base,k+1,next,poss&table[m],table);
    }
}
void isets(const G& g,U I,U avail){
    budget();
    if(!canonical(I))return;
    ++cnt.ip;eval(g);
    if(g.n==15)return;
    if(g.n<=13){
        U poss=0;array<U,128> table{};
        for(U q=single;q;q&=q-1){
            int m=lo(q);
            // Any existing vertex folding to this clique vertex will
            // STILL fold to it after adding all later clique vertices:
            // all of those are adjacent to the proposed fold target.
            bool fold=false;
            for(int i=0;i<g.n;++i)if(!(g.a[i]&~M(m))){fold=true;break;}
            if(fold || !columns(I|B(m)))continue;
            G p=g.add(m);
            if(p.cap() && !p.new6() && p.anti(g.n))poss|=B(m);
        }
        if(sizeU(poss)>=2 && g.n+sizeU(poss)>=10){
            for(U q=poss;q;q&=q-1){
                int m=lo(q);G p=g.add(m);
                for(U t=(q&(q-1))&inc[m];t;t&=t-1){
                    int w=lo(t);
                    if(!p.add(M(w)|b(g.n)).new6())table[m]|=B(w);
                }
            }
            cs(g,g.n,0,I,poss,table);
        }
    }
    while(avail){
        int m=lo(avail);avail&=avail-1;
        if(!columns(I|B(m)))continue;
        G p=g.add(m);
        if(p.cap()&&!p.new6())isets(p,I|B(m),avail&inc[m]);
    }
}
void run(){
    if(H.p6())return;
    int p[7]={0,1,2,3,4,5,6};aut.clear();
    do{
        bool ok=true;
        for(int i=1;i<7&&ok;++i)for(int j=0;j<i;++j)
            if(((H.a[i]>>j)^(H.a[p[i]]>>p[j]))&1){ok=false;break;}
        if(ok){
            array<unsigned char,128>a{};
            for(M m=1;m<128;++m)a[m]=a[m&(m-1)]|b(p[ix(m)]);
            aut.push_back(a);
        }
    }while(next_permutation(p,p+7));
    U valid=0;
    for(M m=0;m<128;++m){
        G g=H.add(m);
        if(!g.new6()&&!g.add(b(7)).new6())valid|=B(m);
    }
    U avail=0;single=0;
    for(M m=1;m<128;++m){
        inc[m]=own[m]=other[m]=0;
        for(M z=1;z<128;++z)if((m&~z)&&(z&~m))inc[m]|=B(z);
        G g=H.add(m);
        if(g.new6())continue;
        for(U t=valid;t;t&=t-1){
            M z=lo(t),A=z|b(7);
            G q=g.add(A);
            if(!g.clique(A)&&!q.new6()&&!q.add(b(8)).new6())own[m]|=B(z);
            q=g.add(z);
            if(!q.new6()&&!q.add(b(8)).new6())other[m]|=B(z);
        }
        if(!own[m])continue;
        single|=B(m);bool fold=false;
        for(int v=0;v<7;++v)if(!(m&~(H.a[v]|b(v))))fold=true;
        if(!fold)avail|=B(m);
    }
    isets(H,0,avail);
}
int main(){
    // Cross-check the incremental chordless-path detector against the
    // full definition on every labeled extension of every five-vertex graph.
    for(int edges=0;edges<1024;++edges){
        G h;h.n=5;int k=0;
        for(int i=0;i<5;++i)for(int j=0;j<i;++j,++k)
            if(edges&b(k)){h.a[i]|=b(j);h.a[j]|=b(i);}
        for(M m=0;m<32;++m){G g=h.add(m);if(g.p6()!=g.new6())return 2;}
    }
    int done=0;
    while(cin>>id){
        H=G{};H.n=7;for(int i=0;i<7;++i)cin>>H.a[i];cnt=Count{};
        try{run();}
        catch(const runtime_error&){
            cout<<"UNFINISHED first incomplete "<<id<<" done "<<done<<" completed counts ";
            total.out();cout<<endl;return 0;
        }
        total.plus(cnt);++done;
        if(done%100==0){cout<<"through "<<id<<" counts ";total.out();cout<<" sec "<<seconds()<<endl;}
    }
    cout<<"EXHAUSTED through "<<id<<" bases "<<done<<" counts ";total.out();cout<<endl;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    graphs = [g for g in nx.graph_atlas_g() if len(g)==7]
    assert len(graphs)==1044
    data = [" ".join(map(str, [i]+[sum(1<<w for w in graphs[i][v]) for v in range(7)]))
            for i in range(574,len(graphs))]
    with TemporaryDirectory(prefix="ambient_suffix_") as tmp:
        f=Path(tmp)/"s.cpp"
        exe=Path(tmp)/"s"
        f.write_text(src)
        subprocess.run([cc,"-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
        print("suffix 574..1043; counts: I-prefixes, tested patterns, structural, "
              "internally resistant, all owner rows feasible, covered",flush=True)
        subprocess.run([str(exe)],input="\n".join(data)+"\n",text=True,check=True,timeout=277)
else:
    print("Compiler unavailable: seven-extra suffix unfinished.")
```
