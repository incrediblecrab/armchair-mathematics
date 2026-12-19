```python
from ctypes import CDLL, c_void_p, c_char_p, c_int
from ctypes.util import find_library
from itertools import product

# Test all admissible m at once by widening n=2^(m-1) to n=8p, 4<=m<=4p.
# ISL projects and subtracts sets of integer points, not real polytopes.
lib = find_library("isl")
print("Integer Set Library:", lib, flush=True)
if lib:
    isl = CDLL(lib)
    def bind(name, result, *args):
        f = getattr(isl, "isl_" + name)
        f.restype, f.argtypes = result, list(args)
        return f

    ptr = c_void_p
    ctx = bind("ctx_alloc", ptr)()
    read = bind("set_read_from_str", ptr, ptr, c_char_p)
    sub = bind("set_subtract", ptr, ptr, ptr)
    coal = bind("set_coalesce", ptr, ptr)
    empty = bind("set_is_empty", c_int, ptr)
    free = bind("set_free", ptr, ptr)
    sample = bind("set_sample_point", ptr, ptr)
    point_str = bind("point_to_str", c_char_p, ptr)
    point_free = bind("point_free", ptr, ptr)

    def region(condition):
        text = "{ [p,u,a,b,c,e] : " + condition + " }"
        result = read(ctx, text.encode())
        assert result, text
        return result

    # Capacities are 2a+fa,...,2e+fe; m=2u+v.
    # For h=2(z-t+j)/n, the cyclic congruence is equivalent to
    # j=t-z+h*n/2 and z=h mod 2. Fix also s=t mod 2.
    # Then x,z have parity r=h mod 2, and y,t have parity s.
    def witness(h, s, nonempty, flags, v):
        fa, fb, fc, fe = flags
        r = h % 2
        da, db, dc, de = (int(r > fa), int(s > fb),
                          int(r > fc), int(s > fe))
        # z=2Z+r, t=2T+s. After fixing them, the remaining half-count
        # can be split between x and y iff it lies in [0,a-da+b-db].
        jlo = int(nonempty)
        jhi_const = v if nonempty else 0
        dlo = (jlo + r - s + 1)//2
        dhi = (jhi_const + r - s)//2
        upper = f"u+({dhi})" if nonempty else str(dhi)
        k = 8 if nonempty else 12
        return region(
            f"a>={da} and b>={db} and exists (Z,T : "
            f"0<=Z<=c-{dc} and 0<=T<=e-{de} and "
            f"0<={k}p-{r+s}-Z-T<=a+b-{da+db} and "
            f"{dlo}<=T-Z{2*h:+d}p<={upper})"
        )

    holes = []
    for flags in product(range(2), repeat=4):
        v = sum(flags) % 2
        remainder = region(
            f"p>=1 and 4<=2u+{v}<=4p and "
            f"a>=0 and b>=0 and c>=0 and e>=0 and "
            f"a+b+c+e+u=16p-{(sum(flags)+v)//2}"
        )
        for nonempty in (False, True):
            # For j=0, |z-t|<=3n. Otherwise |z-t|<=2n and j<=n/2.
            hs = range(-4, 6) if nonempty else range(-6, 7)
            for h in sorted(hs, key=abs):
                for s in (range(2) if nonempty else [h % 2]):
                    remainder = coal(sub(remainder, witness(h, s, nonempty, flags, v)))
                    assert remainder
                status = empty(remainder)
                assert status in (0, 1)
                if status:
                    break
            if status:
                break
        if status:
            free(remainder)
            print("capacity parities", flags, "uncovered set empty", flush=True)
        else:
            pt = sample(remainder)
            example = point_str(pt).decode()
            point_free(pt)
            holes.append((flags, example))
            print("capacity parities", flags, "widened-domain hole", example, flush=True)
    print("widened-domain parity classes with holes:", len(holes), "of 16")
```
