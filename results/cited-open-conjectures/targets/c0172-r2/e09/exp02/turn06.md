```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Expand the same hub experiment to arbitrary face markings. Compute exact
# per-shore dominance first; no cross-geometry dominance is needed here.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
struct Rec {unsigned short rainbow, bad; U masks;};
struct Word {vector<Rec> data; int forbidden=0;};
struct Table {int mark; vector<vector<U>> rows; vector<int> keys;};
int pc(U x){return __builtin_popcount(x);}
void insertmax(vector<U>& a,U x){
    for(U y:a)if((x&y)==x)return;
    a.erase(remove_if(a.begin(),a.end(),[&](U y){return (x&y)==y;}),a.end());
    a.push_back(x);
}
bool below(const vector<U>& small,const vector<U>& big){
    for(U x:small){
        bool ok=false;
        for(U y:big)if((x&y)==x){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
void run(int s,int lo,int hi){
    vector<string> f=s?vector<string>{"01c","123","13b","1bc","347","37b","456","467","78b","89b","9ab"}
                      :vector<string>{"019","089","126","167","179","236","345","356","789"};
    int n=s?13:10, nf=f.size(), all=(1<<nf)-1,k=hi-lo+1;
    int base=s?(all^1^8):(all^2^256);
    int seam=((1<<k)-1)<<lo;
    vector<int> fv(nf),nb(n),outside,cover(all+1);
    vector<array<int,3>> face;
    for(int i=0;i<nf;i++){
        array<int,3> a{};
        for(int j=0;j<3;j++){char ch=f[i][j];a[j]=ch<='9'?ch-'0':10+ch-'a';fv[i]|=1<<a[j];}
        for(int v:a)nb[v]|=fv[i]^(1<<v);
        face.push_back(a);
    }
    for(int i=0;i<n;i++)if(!(seam>>i&1))outside.push_back(i);
    vector<int> closure(all+1),todo;
    for(int m=0;m<=all;m++){
        for(int i=0;i<nf;i++)if(m>>i&1)cover[m]|=fv[i];
        for(int i=0;i<nf;i++)if(!(fv[i]&~cover[m]))closure[m]|=1<<i;
        if(closure[m]==m)todo.push_back(m);
    }
    for(int m=0;m<=all;m++){
        int z=closure[m];
        assert((m&z)==m && cover[z]==cover[m] && closure[z]==z);
    }
    // A marked corner is satisfied by the missing fourth color. Extra
    // marks with unchanged corner union only restrict eligible core words.
    stable_sort(todo.begin(),todo.end(),[&](int a,int b){
        return make_pair(pc(a^base),-pc(a))<make_pair(pc(b^base),-pc(b));
    });
    vector<Word> W; int c[13]{}, need[13]{};
    for(int v=0;v<n;v++)need[v]=min(3,pc(nb[v]));
    function<void(int,int)> path=[&](int i,int used){
        if(i<k){
            for(int z=0;z<min(used+1,4);z++){c[lo+i]=z;path(i+1,max(used,z+1));}
            return;
        }
        W.emplace_back();auto& w=W.back();
        for(int j=0;j<nf;j++){
            int seen=0;
            for(int v:face[j])if(seam>>v&1){
                if(seen>>c[v]&1)w.forbidden|=1<<j;
                seen|=1<<c[v];
            }
        }
        vector<Rec>& data=w.data;
        int nfill=1<<(2*outside.size());data.reserve(nfill);
        for(int assign=0;assign<nfill;assign++){
            int a=assign;for(int v:outside){c[v]=a&3;a>>=2;}
            int R=0,D=0;U m=0;
            for(int j=0;j<nf;j++){
                auto [u,v,x]=face[j];
                if(c[u]!=c[v] && c[u]!=c[x] && c[v]!=c[x])R|=1<<j;
            }
            for(int v=0;v<n;v++){
                int colors=0;
                for(int b=nb[v];b;b&=b-1)colors|=1<<c[__builtin_ctz(b)];
                if(seam>>v&1)m|=U(pc(colors)>=3?15:colors)<<(4*(v-lo));
                else if(pc(colors)<need[v])D|=1<<v;
            }
            data.push_back({(unsigned short)R,(unsigned short)D,m});
        }
        sort(data.begin(),data.end(),[](Rec a,Rec b){
            if(a.rainbow!=b.rainbow)return a.rainbow<b.rainbow;
            if(a.bad!=b.bad)return a.bad<b.bad;
            return a.masks<b.masks;
        });
        data.erase(unique(data.begin(),data.end(),[](Rec a,Rec b){
            return a.rainbow==b.rainbow && a.bad==b.bad && a.masks==b.masks;
        }),data.end());
    };
    path(0,0);
    vector<Table> front;
    for(int m:todo){
        Table t{m,vector<vector<U>>(W.size()),{}};
        vector<char> done(W.size(),0);
        U forced=0;for(int i=0;i<k;i++)if(cover[m]>>(lo+i)&1)forced|=15u<<(4*i);
        U full=k==8?~0u:((1u<<(4*k))-1);
        auto row=[&](int i)->const vector<U>&{
            auto& out=t.rows[i];
            if(!done[i]){
                done[i]=1;
                if(!(m&W[i].forbidden))for(Rec r:W[i].data){
                    if((m&~r.rainbow)||(r.bad&~cover[m]))continue;
                    U x=forced|r.masks;
                    insertmax(out,x);if(x==full)break;
                }
            }
            return out;
        };
        bool redundant=false;
        for(auto& d:front){
            bool ok=true;
            for(int i:d.keys)if(!below(d.rows[i],row(i))){ok=false;break;}
            if(ok){redundant=true;break;}
        }
        if(redundant)continue;
        for(int i=0;i<(int)W.size();i++)if(!row(i).empty())t.keys.push_back(i);
        front.erase(remove_if(front.begin(),front.end(),[&](const Table& d){
            if(t.keys.size()>d.keys.size())return false;
            for(int i:t.keys)if(!below(t.rows[i],d.rows[i]))return false;
            return true;
        }),front.end());
        front.push_back(move(t));
    }
    vector<int> masks;size_t rows=0;
    for(auto& t:front){
        masks.push_back(t.mark);
        for(auto& r:t.rows)rows+=r.size();
    }
    sort(masks.begin(),masks.end());
    cout<<"shore "<<(s?'R':'L')<<" interval "<<lo<<"-"<<hi
        <<" markings "<<all+1<<" corner closures "<<todo.size()
        <<" minimal tables "<<masks.size()<<" maximal rows therein "<<rows
        <<" marking masks (decimal, bit 0 = first listed face):";
    for(int m:masks)cout<<" "<<m;
    cout<<endl;
}
int main(){for(int s:{0,1})for(auto p:{pair{0,6},pair{1,7},pair{0,7}})run(s,p.first,p.second);}
'''
with TemporaryDirectory(prefix="spokemarks-",dir=".") as d:
    p=Path(d).resolve()
    (p/"main.cc").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-o",str(p/"calc"),str(p/"main.cc")],check=True)
    subprocess.run([str(p/"calc")],check=True)
```
