"""
SageMath implementation of Theorem 4
Author: Brahim chnioune et al.
"""

import time
from datetime import timedelta

def main():
    # ============================================================
    # Application to Theorem 4
    # ============================================================
    print('\n')
    n, alpha, beta, delta, theta = var('n alpha beta delta theta')

    n = 3
    r = n
    s = 41 # defines \ell

    # ============================================================
    # Definition of p and q
    # ============================================================
    pp = 897911503971289891708421751599817619
    qq = 897911503971289891708485523274228627
    p = max(pp, qq)
    q = min(pp, qq)
    N = p * q
    phi = (p^n - 1) * (q^n - 1)

    # ============================================================
    # Definition of v0, w0 and w
    # ============================================================
    v0 = 1226581238675


    w0 = Mod(2*v0 + (N - v0^2)*v0^(-1), 2^(2*s)).lift()


    w = (p + q - w0)/2^(2*s)


    # ============================================================
    # Key generation
    # ============================================================
    nbits_d1 = 241
    nbits_d2 = 240
    msb_bits = 60

    if msb_bits > min(nbits_d1, nbits_d2):
        raise ValueError("Shared MSB bits must be <= min(bit-lengths)")

    # Random coprime integer helper
    def rd(nbits, phi_val):
        while True:
            x_val = ZZ.random_element(2^(nbits-1), 2^nbits)
            if gcd(x_val, phi_val) == 1:
                return x_val

    # Generate shared MSB
    D = rd(msb_bits, phi)

    # Generate d1, d2
    lsb1 = nbits_d1 - msb_bits
    lsb2 = nbits_d2 - msb_bits

    while True:
        r1 = ZZ.random_element(0, 2^lsb1)
        r2 = ZZ.random_element(0, 2^lsb2)

        d1 = D*2^lsb1 + r1
        d2 = D*2^lsb2 + r2

        if d1.nbits() == nbits_d1 and d2.nbits() == nbits_d2:
            if gcd(d1, phi) == 1 and gcd(d2, phi) == 1:
                break

    e1 = Mod(1/d1, phi).lift()
    e2 = Mod(1/d2, phi).lift()

    k1 = (e1*d1 - 1)/phi
    k2 = (e2*d2 - 1)/phi

    a0_val = N - w0 + 1
    c0 = e1 - e2

    # The targeted root
    xx1 = d1 - d2
    xx2 = k1
    xx3 = k2
    xx4 = w

    # ============================================================
    # Computing the exponents alpha, delta, theta
    # ============================================================
    alpha1 = numerical_approx(log(e1)/log(N), digits=5)
    alpha2 = numerical_approx(log(e2)/log(N), digits=5)
    delta1 = numerical_approx(log(abs(d1))/log(N), digits=5)
    delta2 = numerical_approx(log(abs(d2))/log(N), digits=5)
    beta = numerical_approx(log(abs(d1-d2))/log(N), digits=5)
    alpha = max(alpha1, alpha2)
    delta = max(delta1, delta2)
    theta = numerical_approx(log(2^s)/log(N), digits=5)

    # ============================================================
    # The bounds X1, X2, X3, X4
    # ============================================================
    m = 2
    t = 2
    
    X1 = floor(N^delta)
    X2 = floor(2 * N^(alpha + delta - n))
    X3 = floor(2 * N^(alpha + delta - n))
    X4 = floor((1+sqrt(2)) * N^(1/2 - 2*theta))

    # ============================================================
    # Construction of the polynomial f
    # ============================================================
    R1.<x1, x2, x3, x4> = ZZ[]
    f = e1*e2*x1 - (e2*x2 - e1*x3)*(-2^(6*s)*x4^3-3*w0*2^(4*s)*x4^2-3*(w0^2-N)*2^(2*s)*x4+N^3-w0^3+3*N*w0+1) + c0


    # ============================================================
    # Factors for making co-prime with c0
    # ============================================================
    W = max(abs(c) for c in f.coefficients())

    factors = {
        'W': W,
        'X1': X1,
        'X2': X2,
        'X3': X3,
        'X4': X4
    }

    def make_coprime_factors(c0_val, factors_dict):
        new = {}
        for name, F_val in factors_dict.items():
            F_val = ZZ(F_val)
            if gcd(c0_val, F_val) == 1:
                new[name + "'"] = F_val
                continue
            found = False
            for k in range(1, F_val):
                Fp = F_val + k
                if gcd(c0_val, Fp) == 1:
                    new[name + "'"] = Fp
                    found = True
                    break
            if not found:
                raise ValueError(f"Unable to render {name} coprime with c0")
        return new

    print("\n=== INITIAL FACTORS ===")
    for name, val in factors.items():
        print(f"{name} = {val}   (gcd(c0, {name}) = {gcd(c0, val)})")

    new_factors = make_coprime_factors(c0, factors)

    print("\n=== FINAL FACTORS (all coprime with c0) ===")
    for name, val in new_factors.items():
        print(f"{name} = {val}   (gcd(c0, {name}) = {gcd(c0, val)})")

    WW = new_factors["W'"]
    XX1 = new_factors["X1'"]
    XX2 = new_factors["X2'"]
    XX3 = new_factors["X3'"]
    XX4 = new_factors["X4'"]

    R_new = WW * (XX1 * XX2 * XX3)^(m-1) * XX4^(n*(m-1)+t)
    print("\n=== Verification : gcd(c0, R_new) ===")
    print("gcd(c0, R_new) =", gcd(c0, R_new))

    # ============================================================
    # Calculation of the modular inverse and final polynomial
    # ============================================================
    a0 = inverse_mod(c0, R_new)
    FF = (a0 * f).change_ring(Integers(R_new))
    F = FF.change_ring(ZZ)

    print("\n=== END OF CONSTRUCTION ===")

    # Monomial helper functions
    def L(m_val, t_val, n_val):
        List = []
        for i1 in srange(m_val+1):  
            for i2 in srange(m_val-i1+1):
                for i3 in srange(m_val-i1-i2+1):
                    for i4 in srange((n_val)*(i2+i3)+t_val+1):  
                        List.append((i1, i2, i3, i4))
        return sorted(List)

    def MM1(m_val, t_val, n_val):
        List = []
        for i1 in srange(m_val, m_val+1):  
            for i2 in srange(m_val-i1+1):
                for i3 in srange(m_val-i1-i2+1):
                    for i4 in srange((n_val)*(i2+i3)+t_val+1):  
                        List.append((i1, i2, i3, i4))
        return List

    def MM2(m_val, t_val, n_val):
        List = []
        for i1 in srange(m_val):  
            for i2 in srange(m_val-i1, m_val-i1+1):
                for i3 in srange(m_val-i1-i2+1):
                    for i4 in srange((n_val)*(i2+i3)+t_val+1):  
                        List.append((i1, i2, i3, i4))
        return List

    def MM3(m_val, t_val, n_val):
        List = []
        for i1 in srange(m_val):  
            for i2 in srange(m_val-i1):
                for i3 in srange(m_val-i1-i2, m_val-i1-i2+1):
                    for i4 in srange((n_val)*(i2+i3)+t_val+1):  
                        List.append((i1, i2, i3, i4))
        return List

    def K(m_val, t_val, n_val):
        A = MM1(m_val, t_val, n_val)
        B = MM2(m_val, t_val, n_val)
        C = MM3(m_val, t_val, n_val)
        return A + B + C

    M = L(m, t, n)           
    S = L(m-1, t, n)         
    col_indices = M

    # ============================================================
    # Lattice Matrix Construction
    # ============================================================
    M1 = Matrix(0, len(col_indices))

    for idx in M:   
        i1, i2, i3, i4 = idx
        if idx in S:
            G_poly = x1^i1*x2^i2*x3^i3*x4^i4 * F * \
                     XX1^(m-1-i1) * XX2^(m-1-i2) * XX3^(m-1-i3) * XX4^((n)*(m-1)-i4+t)
            H = G_poly(x1*XX1, x2*XX2, x3*XX3, x4*XX4)
            row_vec = vector([H[x1^a*x2^b*x3^c*x4^d] for (a,b,c,d) in col_indices])
        else:
            H_poly = x1^i1*x2^i2*x3^i3*x4^i4 * R_new
            H = H_poly(x1*XX1, x2*XX2, x3*XX3, x4*XX4)
            row_vec = vector([H[x1^a*x2^b*x3^c*x4^d] for (a,b,c,d) in col_indices])

        M1 = M1.stack(row_vec)

    print("Lattice matrix dimension:", M1.nrows(), "x", M1.ncols())
    print('(n,m,t)=', (n, m, t))

    # ============================================================
    # LLL Reduction
    # ============================================================
    start_time = time.monotonic()
    MR = M1.LLL() 
    end_time = time.monotonic()
    print('\nTime of LLL:', timedelta(seconds=end_time - start_time))

    # Recover polynomials from LLL matrix
    L3 = [(x1/XX1)^(i1) * (x2/XX2)^(i2) * (x3/XX3)^(i3) * (x4/XX4)^(i4) for (i1,i2,i3,i4) in M]
    LL = []
    for i in srange(len(M)):
        D = MR[i,:] * transpose(matrix([L3]))
        LL.append(D[0,0])

    # Filter polynomials that evaluate to 0 at the target root
    Lis = []
    for i in srange(len(M)):
        G = LL[i]
        if G(xx1, xx2, xx3, xx4) == 0:
            Lis.append(i)

    # ============================================================
    # Gröbner Basis Technique (Pure SageMath approach)
    # ============================================================
    start_time = time.monotonic()
    Gg = [LL[i] for i in Lis]
    
    # Define a Polynomial Ring over QQ for variety computation
    R_sol.<y1, y2, y3, y4> = PolynomialRing(QQ, order='lex')
    Gg_QQ = [R_sol(poly) for poly in Gg]
    I = Ideal(Gg_QQ)
    
    print('\n Gröbner basis computation...')
    try:
        sols = I.variety()
        print('\nThe list of solutions is:')
        print(sols)
    except Exception as e:
        print(f"Could not compute variety directly: {e}")
        print("Falling back to raw Groebner Basis generator equations:")
        print(I.groebner_basis())

    end_time = time.monotonic()
    print('\nTime of Groebner basis technique:', timedelta(seconds=end_time - start_time))

    # ============================================================
    # Final summary 
    # ============================================================
    print("\n" + "="*80)
    print("                 FINAL PARAMETERS")
    print("="*80)
    print(f"\n[+] Public parameters\nN  = {N}\ne1 = {e1}\ne2 = {e2}")
    print(f"\n[+] Exponents\nalpha = {alpha}\nbeta  = {beta}\ndelta = {delta}\ntheta = {theta}")
    print(f"\n[+] Parameters in prime sharing\nv0 = {v0}\nw0 = {w0}")
    print(f"\n[+] Lattice parameters\nv = {m}\nt = {t}\nLattice shape = {M1.nrows()} x {M1.ncols()}")
    print(f"\n[+] Bounds\nZ1 = {X1}\nZ2 = {X2}\nZ3 = {X3}\nZ4 = {X4}")
    print(f"\n[+] Recovered roots\nz1 = {xx1}\nz2 = {xx2}\nz3 = {xx3}\nz4 = {xx4}")
    print(f"\n[+] Prime factors\np = {p}\nq = {q}")
    print(f"\n[+] Private exponents\nd1 = {d1}\nd2 = {d2}")
    print(f"\n[+] Auxiliary integers\nk1 = {k1}\nk2 = {k2}")


if __name__ == "__main__":
    main()