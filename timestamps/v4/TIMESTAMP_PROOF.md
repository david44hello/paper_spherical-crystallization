# Cryptographic Timestamp Proof — paper_spherical-crystallization (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_spherical-crystallization (v4)`
- **Proof Package Generated:** `2026-12-28 08:11:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5860697844c1a750cb04c1304d65643b6f838b4d895fc9e08b6e3587f1a35fc4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 08:11:05 UTC** (signed by DigiCert, serial `0xFCFA7CB1AB63BFA92A805EA041D6AF73`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 08:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `spherical_crystallization_v4.pdf` | 1,456,280 | `7b1b651210626efae886e74b1cb25057a7f6b8c55b9b91bce506ea55247f959d` |
| `spherical_crystallization_v4.tex` | 124,732 | `5efe44c2f4b02d4c9570f077ae3c2e403d8a928795ed916e246764712efe6592` |
| `spherical_crystallization_v4_source.zip` | 1,866,722 | `e39cbd70be4cc5af7a8eafdf594fb6cc75f58601de09434f4ac4045cb65fb189` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5860697844c1a750cb04c1304d65643b6f838b4d895fc9e08b6e3587f1a35fc4`) at **`2026-12-28 08:11:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `spherical_crystallization_v4.pdf.tsr` certifies `spherical_crystallization_v4.pdf` (SHA-256 `7b1b651210626efae886e74b1cb25057a7f6b8c55b9b91bce506ea55247f959d`) at **`2026-12-28 08:11:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5860697844c1a750cb04c1304d65643b6f838b4d895fc9e08b6e3587f1a35fc4`) — **Pending Bitcoin confirmation — submitted 2026-12-28 08:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `spherical_crystallization_v4.pdf.ots` certifies `spherical_crystallization_v4.pdf` (SHA-256 `7b1b651210626efae886e74b1cb25057a7f6b8c55b9b91bce506ea55247f959d`) — **Pending Bitcoin confirmation — submitted 2026-12-28 08:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25709239
- **GitHub:** https://github.com/david44hello/paper_spherical-crystallization/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25709239`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_spherical-crystallization/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_spherical-crystallization`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `spherical_crystallization_v4.pdf` and `spherical_crystallization_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
