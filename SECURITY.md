# Security Policy

## Research-Grade Status

`Pixels++` v0.1 is a research-grade reference implementation of Repaired Pixel++ over BLS12-381 (`blst` v0.3.17). It accompanies the paper *"Cryptanalysis of Pixel+ and Pixel++, and a Repair of Pixel++"* and is intended for protocol evaluation, interoperability testing, and formal verification studies. Do not deploy v0.1 directly to mainnet consensus custody without completing an independent third-party audit, hardware erasure-provider qualification, and per-host constant-time qualification (`dudect` on the deployment CPU).

## Cryptographic and System Trust Boundaries

Every deployment of `Pixels++` depends on explicit assumptions outside the scope of the repository's software checks:

- **Pairing backend:** BLS12-381 curve and pairing arithmetic is delegated to pinned Supranational `blst` v0.3.17 (C and assembly).
- **Operating system and hardware:** Guarded arenas rely on OS kernel enforcement of `mlock`, `PROT_NONE`, `MADV_DONTFORK`, and `MADV_DONTDUMP`, as well as the absence of unmodeled microarchitectural side channels on the target CPU.
- **External erasure anchor:** Persistent forward security across host crashes and disk snapshots relies on an external key-management or HSM erasure provider committing monotonic generations and destroying prior sealing keys.
- **Consensus finality feed:** In Mode 1 (slot-tag puncturing), synchronized slot reconciliation relies on an authenticated finality source.
- **Cryptographic assumptions:** Unforgeability of Repaired Pixel++ relies on the `2-wBDHI*_3` assumption in Type-3 bilinear groups and the random-oracle model.

## Reporting a Vulnerability

Please report security issues privately through GitHub Security Advisories on this repository before public disclosure. Include a minimal reproducer, affected files, and build configuration.
