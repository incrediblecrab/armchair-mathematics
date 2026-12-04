```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import shutil

# Ejection search: canonicalise an avoiding 37-middle, delete two vertices of
# its extension hitting every red cycle, and canonicalise the new middle.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using G=array<U,39>;
const int n=37;
const U ALL=(1ULL<<37)-1;
U bit(int i){return 1ULL<<i;}
U low(int k){return bit(k)-1;}
int take(U &m){int t=__builtin_ctzll(m); m&=m-1; return t;}
int pc(U m){return __builtin_popcountll(m);}
mt19937_64 rnd(41304);
int pick(int n){return rnd()%n;}

struct Sol {int cost=10000,b=-2; U F=0,Y=0;};
Sol eval(const G &r){
    G B{},A{},p{},five{},six{};
    U D=0,F=0;
    for(int i=0;i<n;i++) A[i]=B[i]=ALL & ~low(i+1) & ~r[i];
    for(int s=3;s<=7;s++){
        if(s%2){
            U acc=0;
            for(int i=n-1;i>=0;i--){
                U old=A[i];
                A[i]=acc&B[i]; acc|=old;
                if(s==5 && A[i]) D|=bit(i);
                if(s==7 && A[i]) return {};
            }
        } else {
            for(int i=0;i<n;i++){
                U a=A[i];
                A[i]=B[i] & (-((a & -a)<<1));
                if(s==6) F|=A[i];
            }
        }
    }
    p=r;
    for(int s=3;s<=7;s++){
        for(int i=0;i<n;i++){
            U z=0,m=p[i];
            while(m) z|=r[take(m)];
            p[i]=z;
            if(s==7 && (z&r[i])) return {};
        }
        if(s==5) five=p;
        if(s==6) six=p;
    }
    int x=0;
    for(U t=F;t;) x+=pc(six[take(t)]&F);
    Sol ans;
    auto test=[&](int b,U Y){
        int score=x;
        for(U t=Y;t;) score+=pc(six[take(t)]&Y);
        if(b>=0) for(U t=F;t;) score+=pc(five[take(t)]&Y);
        if(score<ans.cost) ans={score,b,F,Y};
    };
    test(-1,D);
    // For b not in D, Y contains D; blue xy dominates.
    for(U t=D;t;){int b=take(t); test(b,low(b)|(D&~low(b+1)));}
    return ans;
}

G extend(const G &m,Sol s){
    G g{};g[0]=(s.F<<1)|(s.b>=0?bit(38):0);
    for(int i=0;i<n;i++) g[i+1]=(m[i]<<1)|((s.Y&bit(i))?bit(38):0);
    return g;
}
G omit(const G &g,int size,int a,int b){
    auto del=[](U v,int k){return (v&low(k))|((v>>(k+1))<<k);};
    G m{};int j=0;
    for(int i=0;i<size;i++) if(i!=a && i!=b){
        U z=g[i];
        if(b>=0) z=del(z,b);
        m[j++]=del(z,a);
    }
    return m;
}
G dihedral(const G &m,int first,int dir){
    G q{};int v[n];
    for(int i=0;i<n;i++) v[i]=(first+n+dir*i)%n;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
        if(m[min(v[i],v[j])]&bit(max(v[i],v[j]))) q[i]|=bit(j);
    return q;
}
U fingerprint(const G &m){
    U a=0x9e3779b97f4a7c15ULL;
    for(int i=0;i<n;i++){a^=m[i];a*=0xbf58476d1ce4e5b9ULL;a^=a>>29;}
    return a;
}
G parent(int p){
    int size=p==0?38:39;
    G g{};
    for(int i=0;i<size;i++) for(int j=i+6;j<size;j++) g[i]|=bit(j);
    auto flip=[&](int i,initializer_list<int> js){for(int j:js) g[i-1]^=bit(j-1);};
    if(p<2){
        int a=36+p;
        flip(1,{a,a+1});flip(2,{8,9});flip(3,{9});
        flip(4,{7,8,9,a,a+1});flip(5,{7,8,9,10,a,a+1});
        if(!p){flip(31,{36,38});flip(32,{36,37,38});flip(33,{36,37});}
        else {flip(28,{34});flip(31,{39});flip(32,{37,39});
              flip(33,{37,38,39});flip(34,{37,38});}
    } else{
        flip(1,{7,8,9,10,11});flip(2,{7,37,38});flip(3,{7,8,37,38});flip(4,{10});
        flip(5,{7,8,9,10,37,38});flip(6,{8,9,10,11,37,38});
        flip(32,{37,39});flip(33,{37,38,39});flip(34,{37,38});
    }
    return g;
}

// Enumerate precisely the red cycles of the completed graph; for each possible
// deletion a, intersect all cycles not containing a to get its possible partners.
G partners(const G &g){
    array<G,7> pow{}; pow[1]=g;
    for(int s=2;s<=6;s++) for(int i=0;i<39;i++)
        for(U t=pow[s-1][i];t;) pow[s][i]|=g[take(t)];
    U full=low(39);G out;out.fill(full);
    for(int a=0;a<39;a++){
        auto dfs=[&](auto &self,int v,int rem,U vertices)->void{
            if(!(pow[rem][v]&g[a])) return;
            if(rem==1){
                for(U t=g[v]&g[a];t;){
                    U cycle=vertices|bit(take(t));
                    for(U k=full^cycle;k;) out[take(k)]&=cycle;
                }
            }else{
                for(U t=g[v];t;){int w=take(t);self(self,w,rem-1,vertices|bit(w));}
            }
        };
        dfs(dfs,a,6,bit(a));
    }
    return out;
}

G champ{};int best=10000;
const int LIMIT=36;
array<vector<G>,LIMIT+1> bank;
array<unsigned long long,LIMIT+1> offers{};
unordered_set<U> visited;
long long trials=0,avoiders=0;
void save(const G &m,const Sol &s){
    if(s.cost<best){
        best=s.cost;champ=extend(m,s);
        cout<<"new best "<<best<<" after "<<trials<<" locally scored middles"<<endl;
    }
    if(s.cost>LIMIT) return;
    auto &v=bank[s.cost];
    auto count=++offers[s.cost];
    if(v.size()<480) v.push_back(m);
    else {auto slot=rnd()%count;if(slot<480)v[slot]=m;}
}
void explore(const G &m){
    // Hash-only deduplication is used for heuristic expansion, not seed counts.
    if(visited.size()>2300000) visited.clear();
    if(!visited.insert(fingerprint(m)).second)return;
    ++trials;auto s=eval(m);
    if(s.b!=-2){avoiders++;save(m,s);}
}

int main(){
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int p=0;p<3;p++){
        G g=parent(p);int size=p?39:38;
        long long ct=0,valid=0,minct=0;int least=10000;
        array<int,5> desc{};
        for(int a=0;a<size;a++) for(int b=(p?a+1:-1);b<(p?size:0);b++){
            G m=omit(g,size,a,b);
            for(int dir:{1,-1})for(int first=0;first<n;first++){
                G h=dihedral(m,first,dir);
                auto s=eval(h);ct++;
                if(s.b==-2)continue;
                valid++;
                if(s.cost<least){least=s.cost;minct=0;desc={a+1,b+1,first+1,dir,s.b+1};}
                if(s.cost==least)minct++;
                if(visited.insert(fingerprint(h)).second) save(h,s);
            }
        }
        cout<<"seed orbit "<<p<<" labelled total/avoiding/minimum/frequency "
            <<ct<<" "<<valid<<" "<<least<<" "<<minct<<" representative";
        for(int v:desc)cout<<" "<<v;
        cout<<endl;
    }
    long long rounds=0, ejects=0, flips=0, cuts=0;
    while(best && elapsed()<218){
        vector<int> levels;
        for(int i=0;i<=LIMIT;i++)if(!bank[i].empty())levels.push_back(i);
        int k=pick(levels.size());
        if(pick(6)) k=min(k,pick(levels.size()));
        if(pick(2)) k=min(k,pick(levels.size()));
        if(pick(4)==0)k=0;
        int lev=levels[k];
        G m=bank[lev][pick(bank[lev].size())];
        auto s=eval(m);
        if(rounds++%4==0){
            vector<pair<int,int>> ee;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)ee.emplace_back(i,j);
            shuffle(ee.begin(),ee.end(),rnd);
            for(auto ij:ee){
                G q=m;q[ij.first]^=bit(ij.second);explore(q);flips++;
                if(!best)break;
            }
        }else{
            G g=extend(m,s);G mask=partners(g);
            for(int i=0;i<39 && best;i++)for(U t=mask[i]&~low(i+1);t && best;){
                int j=take(t);
                G q=omit(g,39,i,j);
                explore(q);ejects++;
                // Red cycles are invariant under these reorderings. Blue APs
                // are not, so eval checks internal avoidance again.
                if(pick(4)==0){
                    explore(dihedral(q,pick(n),pick(2)?1:-1));cuts++;
                }
            }
        }
    }
    cout<<"rounds/ejection proposals/flip proposals/extra dihedral proposals "
        <<rounds<<" "<<ejects<<" "<<flips<<" "<<cuts<<endl;
    cout<<"heuristic scored/avoiding "<<trials<<" "<<avoiders<<" best "<<best<<endl;
    cout<<"final toggles (lower endpoint: upper endpoints):"<<endl;
    int re=0;
    for(int i=0;i<39;i++){
        bool head=false;re+=pc(champ[i]);
        for(int j=i+1;j<39;j++)if(bool(champ[i]&bit(j))!=(j-i>=6)){
            if(!head)cout<<i+1<<":";
            head=true;cout<<" "<<j+1;
        }
        if(head)cout<<endl;
    }
    long long total=0,red=0,blue=0;
    auto R=[&](int i,int j){return bool(champ[i]&bit(j));};
    for(int a=0;a<39;a++)for(int b=a+1;b<39;b++)for(int c=b+1;c<39;c++)
    for(int d=c+1;d<39;d++)for(int e=d+1;e<39;e++)
    for(int f=e+1;f<39;f++)for(int h=f+1;h<39;h++){
        total++;
        if(R(a,b)&&R(b,c)&&R(c,d)&&R(d,e)&&R(e,f)&&R(f,h)&&R(a,h)){
            if(red<10)cout<<"red "<<a+1<<" "<<b+1<<" "<<c+1<<" "<<d+1
                           <<" "<<e+1<<" "<<f+1<<" "<<h+1<<endl;
            red++;
        }
        blue+=!(R(a,h)||R(b,h)||R(b,f)||R(c,f)||R(c,e)||R(d,e));
    }
    cout<<"red edges, septuples, MC7, AP7: "<<re<<" "<<total<<" "<<red<<" "<<blue<<endl;
    return total!=15380937 || blue || ((red==0)!=(best==0));
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    f=p/"middle.cpp"
    f.write_text(src)
    compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        print("No C++ compiler; ejection search not executed.")
    else:
        subprocess.run([compiler,"-std=c++17","-O3","-march=native",str(f),"-o",str(p/"middle")],
                       check=True,timeout=35)
        subprocess.run([str(p/"middle")],check=True,timeout=242)
```
